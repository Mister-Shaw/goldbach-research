import Mathlib
import Main
import Conjectures.Cuts.Task636e1b9182c92dbd48d71a41
import Conjectures.Cuts.Task75a92d36732d0daee7a8d532
import Conjectures.Goldbach.MertensAbelBridge

/-! The research desk's bundled Main module supplies the ordinary Riemann hypothesis. -/

/-! Adapted from goldbach-proofs Taskb93db93f40543af2742c3607 (Apache-2.0).
The spectral log threshold is 981; the small-angle sine estimate recovers a sharper lower bound, and the central weight is bounded by 2^(-700).
The finite-band estimate and weighted Mertens transfer adapt the verified
community proof in Task636e1b9182c92dbd48d71a41 (Apache-2.0). Above height 1024
we use the zero-free region in Task75a92d36732d0daee7a8d532. -/
noncomputable section

namespace MertensLowerBand981
open Real Finset MertensCountedBand MertensWeightedSecant

def criticalWeightQ : ℚ := 1 / 2 ^ 700
noncomputable def criticalWeight : ℝ := criticalWeightQ
theorem criticalWeight_eq : criticalWeight = 1 / (2 : ℝ) ^ 700 := by
  norm_num [criticalWeight, criticalWeightQ]

def bandDenQ (n : ℕ) : ℚ :=
  if 80 ≤ n then max 2 ((636 / 100) * (logCapQ n - 24 / 10)) else MertensOffsetBand.bandDenQ n

-- Keep four Taylor terms beyond the constant when bounding the residual exponential.
def quarticDecay (K : ℕ) (d : ℚ) : ℚ :=
  let s := MertensOffsetBand.residual K d
  1 / ((2 : ℚ) ^ MertensOffsetBand.bits K d * (1+s+s^2/2+s^3/6+s^4/24))

private theorem power_decay {x b : ℝ} (hx : 0 < x) (K : ℕ) (hL : (K:ℝ) ≤ log x)
    (d : ℚ) (hd : 0 < d) (hb : b ≤ 1-1/(d:ℝ)) :
    x^(b-1) ≤ (quarticDecay K d : ℝ) := by
  let c : ℝ := 0.693148
  let k := MertensOffsetBand.bits K d
  let s := (K:ℝ)/(d:ℝ)-c*(k:ℝ)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : (k:ℚ) ≤ (K:ℚ)/(693148/1000000*d) := Nat.floor_le (by positivity)
  have hr := (Rat.cast_le (K:=ℝ)).mpr hn
  push_cast at hr
  have hden : (0:ℝ) < 693148/1000000*(d:ℝ) := by positivity
  have hh := (le_div_iff₀ hden).mp hr
  have hs : 0 ≤ s := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').2
    dsimp [c]
    linarith only [hh]
  have hlog : 0 ≤ log x := (Nat.cast_nonneg K).trans hL
  have hz := mul_le_mul_of_nonneg_right hb hlog
  have hdiv := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hd'.le)
  have hmain : log x*(b-1) ≤ -((K:ℝ)/(d:ℝ)) := by
    rw [one_div] at hz
    rw [div_eq_mul_inv]
    linarith only [hz,hdiv]
  have h2 : (2:ℝ)^k ≤ exp (c*(k:ℝ)) := by
    rw [mul_comm,exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    apply (log_le_iff_le_exp (by norm_num : 0 < (2:ℝ))).mp
    dsimp [c]; linarith only [log_two_lt_d9]
  let poly := 1+s+s^2/2+s^3/6+s^4/24
  have hp : 0 < poly := by dsimp [poly]; positivity
  have hf : poly ≤ exp s := by
    have h := Real.sum_le_exp_of_nonneg hs 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    dsimp [poly]
    linarith only [h]
  have he := mul_le_mul h2 hf hp.le (exp_pos _).le
  rw [←exp_add,show c*(k:ℝ)+s = (K:ℝ)/(d:ℝ) by dsimp [s]; ring] at he
  rw [rpow_def_of_pos hx]
  apply (exp_le_exp.mpr hmain).trans
  rw [exp_neg,←one_div]
  have hbound := one_div_le_one_div_of_le (mul_pos (by positivity : 0 < (2:ℝ)^k) hp) he
  apply hbound.trans_eq
  simp only [quarticDecay,MertensOffsetBand.residual,k,s,c,poly]
  push_cast
  norm_num

def weightQ (K : ℕ) (n : ℕ) : ℚ := countCapQ n*(quarticDecay K (bandDenQ n)+criticalWeightQ)/2

noncomputable def off (K : ℕ) (n : ℕ) : ℝ := quarticDecay K (bandDenQ n)
noncomputable def weight (K : ℕ) (n : ℕ) : ℝ := weightQ K n

theorem weight_eq (K n : ℕ) : weight K n = countCap n*(off K n+criticalWeight)/2 := by
  simp [weight,weightQ,countCap,off,criticalWeight]

theorem high_den (n : ℕ) (hn : 80 ≤ n) : (bandDenQ n : ℝ) =
    max 2 ((636 / 100) * (logCap n - 24 / 10)) := by
  simp [bandDenQ,hn,logCap]

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉ : ℤ)/(10^25 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)


open MertensE064

private theorem sin_cap {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) :
    |sin a| ≤ a*(1-0.11*a^2) := by
  have hz : 0 ≤ a/4 := by positivity
  have hq : (a/4)^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2-a by linarith) (show 0 ≤ 2+a by linarith)]
  have hsin : 23/24*(a/4) ≤ sin (a/4) := by
    nlinarith only [Real.sin_ge_sub_cube hz,mul_le_mul_of_nonneg_right hq hz]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 23/24*(a/4)) hsin 2
  have hcos : cos (a/2) ≤ 1-0.11*a^2 := by
    rw [show a/2=2*(a/4) by ring,cos_two_mul_eq_one_sub]
    nlinarith only [hsq,sq_nonneg a]
  have hC := Real.cos_nonneg_of_mem_Icc (x:=a/2)
    (show a/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith only [ha,Real.pi_gt_three], by linarith only [ha2,Real.pi_gt_three]⟩)
  rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha,by linarith only [ha2,Real.pi_gt_three]⟩),
    show sin a=2*sin (a/2)*cos (a/2) by conv_lhs => rw [show a=2*(a/2) by ring,sin_two_mul]]
  calc 2*sin (a/2)*cos (a/2) ≤ 2*(a/2)*cos (a/2) :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity : 0 ≤ a/2)) (by norm_num)) hC
       _ ≤ _ := by simpa only [show 2*(a/2)=a by ring] using mul_le_mul_of_nonneg_left hcos ha

def pieces (n : ℕ) : ℕ := if 114 ≤ n ∧ n < 211 then 8 else 1
private theorem pieces_pos (n : ℕ) : 0 < pieces n := by unfold pieces; split <;> decide
def nodeQ (n i : ℕ) : ℚ := gridQ n+(upperQ n-gridQ n)*i/(pieces n)
noncomputable def node (n i : ℕ) : ℝ := nodeQ n i
private theorem node_eq (n i : ℕ) : node n i = grid n+(upper n-grid n)*(i:ℝ)/(pieces n) := by
  simp [node,nodeQ,grid,upper]
private theorem node_zero (n : ℕ) : node n 0 = grid n := by simp [node_eq]
private theorem node_last (n : ℕ) : node n (pieces n) = upper n := by
  have hp : (pieces n : ℝ) ≠ 0 := by exact_mod_cast (pieces_pos n).ne'
  rw [node_eq]; field_simp; ring
private theorem node_mono (n : ℕ) : Monotone (node n) := by
  intro a b hab
  rw [node_eq,node_eq]
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab)
    (sub_nonneg.mpr (grid_le_upper n))) (Nat.cast_nonneg _)) _

def logCellQ (n i : ℕ) : ℚ := logCapQ n + nodeQ n (i+1)/upperQ n - 1
def denCellQ (n i : ℕ) : ℚ :=
  if 80 ≤ n then max 2 ((636/100)*(logCellQ n i-24/10)) else max 2 ((97/10)*(logCellQ n i-143/100))
def countCellQ (n i : ℕ) : ℚ :=
  let g := nodeQ n i
  let G := nodeQ n (i+1)
  (((G-g)*max 0 (logCapQ n-18/10))/(314/100)+8/10*logCapQ n+20)/g^2
def phaseCell (n i : ℕ) : ℕ :=
  ⌊halfWidthQ*(nodeQ n i+nodeQ n (i+1))/2/(314159/100000)+1/2⌋₊
def radCellQ (n i : ℕ) : ℚ :=
  min 1 (max (phaseCell n i*(31416/10000)-halfWidthQ*nodeQ n i)
     (halfWidthQ*nodeQ n (i+1)-phaseCell n i*(314159/100000)))
def factorCellQ (n i : ℕ) : ℚ :=
  let g := nodeQ n i
  let G := nodeQ n (i+1)
  let cap := min 1 ((4*halfWidthQ^2+(radCellQ n i)^2)/(halfWidthQ*g)^2)
  if halfWidthQ*G ≤ 2 then min cap ((1-(11/100)*(halfWidthQ*g)^2)^2+4/g^2) else cap
def budgetQ (n i : ℕ) : ℚ :=
  let B := (nodeQ n (i+1)+1)*factorCellQ n i + 1/981 + (41/10)/nodeQ n i
  countCellQ n i * (quarticDecay 981 (denCellQ n i)+criticalWeightQ)/2*B
noncomputable def profile981 (t : ℝ) : ℝ := (t+1)*boxFactor t+1/981+4.1/t
theorem profile981_eq (t : ℝ) : profile981 t = (t+1)*boxFactor t+1/981+4.1/t := rfl
private theorem new_profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile981 t := by
  unfold profile981; exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (boxFactor_nonneg _)) (by norm_num)) (by positivity)

private theorem cell_log {n i : ℕ} (hn : n ∈ Ico 16 800) (_hi : i < pieces n) :
    log (node n (i+1)) ≤ (logCellQ n i : ℝ) := by
  have hg : 0 < grid n := by linarith only [grid_ge_four hn]
  have hG : 0 < node n (i+1) := hg.trans_le ((node_zero n) ▸ node_mono n (Nat.zero_le (i+1)))
  have hup := hg.trans_le (grid_le_upper n)
  have h := Real.log_le_sub_one_of_pos (div_pos hG hup)
  rw [log_div hG.ne' hup.ne'] at h
  have he : (logCellQ n i : ℝ) = logCap n + node n (i+1)/upper n - 1 := by simp [logCellQ,logCap,node,upper]
  rw [he]
  linarith only [h,log_upper_le n]

private theorem cell_factor {n i : ℕ} {t : ℝ} (hg : node n i ≤ t) (hG : t ≤ node n (i+1))
    (hp : 0 < node n i) : boxFactor t ≤ (factorCellQ n i : ℝ) := by
  let g := node n i
  let G := node n (i+1)
  let k := phaseCell n i
  have ht := hp.trans_le hg
  have hh : 0 < halfWidth := by norm_num [halfWidth]
  have hQ : (halfWidthQ : ℝ) = halfWidth := by norm_num [halfWidthQ,halfWidth]
  have hR : (radCellQ n i : ℝ) = min 1 (max ((k:ℝ)*3.1416-halfWidth*g)
      (halfWidth*G-k*3.14159)) := by
    dsimp [radCellQ,k,g,G,node]; push_cast; rw [hQ]; norm_num
  have hsin : |sin (halfWidth*t)| ≤ (radCellQ n i : ℝ) := by
    rw [hR]; apply le_min (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
    apply (MertensSineMode.abs_sin_le_shift _ k).trans
    have hpi₁ := mul_le_mul_of_nonneg_left (by linarith only [Real.pi_gt_d6] : 3.14159 ≤ π) (Nat.cast_nonneg k)
    have hpi₂ := mul_le_mul_of_nonneg_left (le_of_lt Real.pi_lt_d4) (Nat.cast_nonneg k)
    apply abs_le.mpr
    constructor
    · have := le_max_left ((k:ℝ)*3.1416-halfWidth*g) (halfWidth*G-k*3.14159)
      have hv : (k:ℝ)*π-halfWidth*t ≤ k*3.1416-halfWidth*g := sub_le_sub hpi₂ (mul_le_mul_of_nonneg_left hg hh.le)
      linarith only [hv,this]
    · exact (sub_le_sub (mul_le_mul_of_nonneg_left hG hh.le) hpi₁).trans (le_max_right ..)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [sq_abs] at hs
  have hbase : boxFactor t ≤
      min 1 ((4*halfWidth^2+(radCellQ n i : ℝ)^2)/(halfWidth*g)^2) := by
    apply le_min (min_le_left _ _)
    apply (min_le_right _ _).trans
    exact div_le_div₀ (by positivity) ((min_le_right _ _).trans (add_le_add le_rfl hs))
      (sq_pos_of_pos (mul_pos hh hp)) (pow_le_pow_left₀ (mul_nonneg hh.le hp.le) (mul_le_mul_of_nonneg_left hg hh.le) 2)
  by_cases hband : halfWidthQ * nodeQ n (i+1) ≤ 2
  · simp only [factorCellQ,ite_eq_left hband]; push_cast; rw [hQ]; apply le_min hbase
    have htwo : halfWidth*G ≤ 2 := by
      rw [←hQ]
      change (halfWidthQ:ℝ)*(nodeQ n (i+1):ℝ) ≤ 2
      exact_mod_cast hband
    have hy := mul_nonneg hh.le ht.le
    have hsg := pow_le_pow_left₀ (mul_nonneg hh.le hp.le) (mul_le_mul_of_nonneg_left hg hh.le) 2
    have hb := (mul_le_mul_of_nonneg_left hG hh.le).trans htwo
    have hsin' := (sin_cap hy hb).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hsg (by norm_num : (0:ℝ)≤0.11)) 1) hy)
    have hso := pow_le_pow_left₀ (abs_nonneg _) hsin' 2
    rw [sq_abs] at hso
    have hN : boxFactor t ≤ (4*halfWidth^2+(halfWidth*t*(1-0.11*(halfWidth*g)^2))^2)/(halfWidth*t)^2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans (add_le_add le_rfl hso)) (sq_nonneg _))
    rw [show (11:ℝ)/100 = 0.11 by norm_num]
    change boxFactor t ≤ (1-0.11*(halfWidth*g)^2)^2 + 4/g^2
    apply hN.trans
    calc _ = (1-0.11*(halfWidth*g)^2)^2 + 4/t^2 := by field_simp [ht.ne',hh.ne']; ring
         _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hg 2))
  · simp only [factorCellQ,ite_eq_right hband]; push_cast; rw [hQ]; exact hbase

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_cells :
    (∑ n ∈ Ico 16 800, ∑ i ∈ range (pieces n), rounded (budgetQ n i)) ≤ (1178/10^9 : ℚ) := by
  decide +kernel

private theorem on_bound {x b : ℝ} (hx : 0 < x) (hL : 981 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ criticalWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0≤log x by linarith)
  have h : log x*(b-1) ≤ -(700*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,criticalWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 700*log 2=(700:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem partition (lo hi : ℕ) (hlim : lo ≤ hi) (Z : Finset ℂ) (cut : ℕ → ℝ) (f : ℂ → ℝ) (budget : ℕ → ℝ)
    (hlo : ∀ z ∈ Z, cut lo < |z.im|) (hhi : ∀ z ∈ Z, |z.im| ≤ cut hi)
    (hmono : ∀ n ∈ Finset.Ico lo hi, cut n ≤ cut (n+1))
    (hband : ∀ n ∈ Finset.Ico lo hi,
      ∑ z ∈ Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)), f z ≤ budget n) :
    (∑ z ∈ Z, f z) ≤ ∑ n ∈ Finset.Ico lo hi, budget n := by
  classical
  let P := fun j : ℕ => Z.filter (fun z => |z.im| ≤ cut j)
  let S := fun j : ℕ => ∑ z ∈ P j, f z
  have h0 : S lo = 0 := by
    have h : P lo = ∅ := Finset.filter_eq_empty_iff.mpr (fun z hz => not_le_of_gt (hlo z hz))
    simp [S,h]
  have ht : P hi = Z := Finset.filter_eq_self.mpr hhi
  have hstep (n : ℕ) (hn : n ∈ Finset.Ico lo hi) : S (n+1)-S n ≤ budget n := by
    have incl : P n ⊆ P (n+1) := by
      intro z hz
      obtain ⟨hzZ,ha⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzZ,ha.trans (hmono n hn)⟩
    have he : P (n+1) \ P n = Z.filter (fun z => cut n < |z.im| ∧ |z.im| ≤ cut (n+1)) := by
      ext z
      simp only [P,Finset.mem_sdiff,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hz,hb⟩,ha⟩
        exact ⟨hz,lt_of_not_ge (fun hg => ha ⟨hz,hg⟩),hb⟩
      · rintro ⟨hz,ha,hb⟩
        exact ⟨⟨hz,hb⟩,fun hh => (not_le_of_gt ha) hh.2⟩
    have hs := Finset.sum_sdiff (f:=f) incl
    rw [he] at hs
    dsimp [S]
    linarith only [hs,hband n hn]
  have htel : ∑ j ∈ Finset.Ico lo hi, (S (j+1)-S j) = S hi-S lo := by
    rw [Finset.sum_Ico_eq_sub _ hlim,Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  have h := Finset.sum_le_sum hstep
  rw [htel,h0,sub_zero] at h
  simpa only [S,ht] using h


private theorem den_pos (n i : ℕ) : 0 < denCellQ n i := by
  unfold denCellQ; split <;> exact lt_of_lt_of_le (by norm_num : (0:ℚ)<2) (le_max_left _ _)

private theorem decay_nonneg (n i : ℕ) : 0 ≤ quarticDecay 981 (denCellQ n i) := by
  have hd := den_pos n i
  have hs : 0 ≤ MertensOffsetBand.residual 981 (denCellQ n i) := by
    unfold MertensOffsetBand.residual
    have hk := Nat.floor_le (show (0:ℚ) ≤ 981/(693148/1000000*denCellQ n i) by positivity)
    change (MertensOffsetBand.bits 981 (denCellQ n i) : ℚ) ≤ _ at hk
    have hp := (le_div_iff₀ (show (0:ℚ) < 693148/1000000*denCellQ n i by positivity)).mp hk
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hd).mpr
    linarith only [hp]
  unfold quarticDecay; dsimp only; positivity

private theorem off_cell {x : ℝ} (hx : 0 < x) (hL : 981 ≤ log x) {n i : ℕ}
    (hn : n ∈ Ico 16 800) (hi : i < pieces n) (z : ℂ)
    (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z = 0)
    (hlo : node n i < |z.im|) (hhi : |z.im| ≤ node n (i+1)) :
    x^(z.re-1) ≤ (quarticDecay 981 (denCellQ n i) : ℝ) := by
  apply power_decay hx 981 hL _ (den_pos n i)
  have h₀ := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hhi).trans (cell_log hn hi)
  by_cases nh : 80 ≤ n
  · have hgrid : (1000 : ℝ) ≤ grid n :=
      (by norm_num [grid_eq, show Nat.mod 80 8 = 0 from rfl] : 1000 ≤ grid 80).trans (grid_mono nh)
    have ht := hgrid.trans ((node_zero n) ▸ node_mono n (Nat.zero_le i))
    have hxi := Task75a92d36Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero ha hb hz
    have gap := Task75a92d36Impl.ZfrModA.zeta_zero_free_region_high hxi (ht.trans hlo.le)
    have h4 := log_le_log (by norm_num : 0<(2:ℝ)^4) (show (2:ℝ)^4≤|z.im| by norm_num; linarith only [ht,hlo])
    rw [log_pow] at h4
    norm_num at h4
    have hp : 0 < (636/100:ℝ)*(log |z.im|-24/10) := by
      apply mul_pos (by norm_num); rw [Real.log_abs]; linarith only [h4,log_two_gt_d9]
    have hden : (636/100:ℝ)*(log |z.im|-24/10) ≤ (denCellQ n i:ℝ) := by
      simp only [denCellQ,ite_eq_left nh,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog _) (by norm_num)).trans (le_max_right _ _)
    linarith only [gap,one_div_le_one_div_of_le hp hden]
  · have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ (denCellQ n i:ℝ) := by
      simp only [denCellQ,ite_eq_right nh,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
      rw [show (97:ℝ)/10 = 9.7 by norm_num,show (143:ℝ)/100 = 1.43 by norm_num]
      apply max_le_max le_rfl
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlog _) (by norm_num : (0:ℝ) ≤ 9.7)
    have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
      lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left _ _)
    exact (MertensStechkin.zeta_region_offset ha hb hz).trans
      (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
private theorem low_spectrum {x : ℝ} (hx : 0 < x) (hL : 981 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*profile981 |z.im|) ≤ 1.178e-6 := by
  classical
  let f := fun z : ℂ => ordinateMass z*x^(z.re-1)*profile981 |z.im|
  have htot := (Rat.cast_le (K:=ℝ)).mpr rounded_cells
  push_cast at htot
  apply le_trans _ (htot.trans (by norm_num))
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid f _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  change (∑ z ∈ F, f z) ≤ _
  rw [Finset.range_eq_Ico]
  apply partition 0 (pieces n) (Nat.zero_le _) F (node n) f _
    (fun z hz => by rw [node_zero]; exact (Finset.mem_filter.mp hz).2.1)
    (fun z hz => by rw [node_last]; exact (Finset.mem_filter.mp hz).2.2)
    (fun i _ => node_mono n (Nat.le_succ i))
  intro i hi
  have hij := (mem_Ico.mp hi).2
  let g := node n i
  let G := node n (i+1)
  have hgg : grid n ≤ g := (node_zero n) ▸ node_mono n (Nat.zero_le i)
  have hGG : G ≤ upper n := (node_last n) ▸ node_mono n (Nat.succ_le_of_lt hij)
  have hg : 3 ≤ g := by linarith only [hgg,grid_ge_four hn]
  have hp : 0 < g := by linarith only [hg]
  have hgG : g ≤ G := node_mono n (Nat.le_succ i)
  let S := band Z g G
  have heq : F.filter (fun z => g < |z.im| ∧ |z.im| ≤ G) = S := by
    ext z
    simp only [F,S,band,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,hgg.trans_lt h.2.1,h.2.2.trans hGG⟩, h.2⟩
  change (∑ z ∈ F.filter _, f z) ≤ _
  rw [heq]
  have mem {z : ℂ} (hz : z∈S) : z∈Z ∧ g < |z.im| ∧ |z.im| ≤ G := Finset.mem_filter.mp hz
  have hmass := ordinate_mass_le hg hgG S (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc : ∑ z∈S, ordinateMass z ≤ (countCellQ n i:ℝ) := by
    have h := hmass.trans (rational_count_cap hp hgG ((log_le_log (hp.trans_le hgG) hGG).trans (log_upper_le n)))
    simpa [countCellQ,g,G,node,logCap,show (18:ℝ)/10=1.8 by norm_num,
      show (314:ℝ)/100=3.14 by norm_num,show (8:ℝ)/10=0.8 by norm_num] using h
  let C : ℝ := ((quarticDecay 981 (denCellQ n i):ℝ)+criticalWeight)/2
  let B : ℝ := (G+1)*(factorCellQ n i:ℝ)+1/981+4.1/g
  have hC : 0 ≤ C := div_nonneg (add_nonneg (by exact_mod_cast decay_nonneg n i)
    (by dsimp [criticalWeight,criticalWeightQ]; positivity)) (by norm_num)
  have hb (t : ℝ) (ht : g ≤ t) (ht' : t ≤ G) : profile981 t ≤ B := by
    apply add_le_add _ (div_le_div_of_nonneg_left (by norm_num) hp ht)
    apply add_le_add _ le_rfl
    exact mul_le_mul (show t+1 ≤ G+1 by linarith only [ht']) (cell_factor ht ht' hp) (boxFactor_nonneg _)
      (by linarith only [hp,hgG] : 0 ≤ G+1)
  have hB := (new_profile_nonneg hp.le).trans (hb g le_rfl hgG)
  have hpair := paired_band_bound Z hZ g G x ((quarticDecay 981 (denCellQ n i):ℝ)) criticalWeight
    (fun z hz => off_cell hx hL hn hij z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.1 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hw := hpair.trans (mul_le_mul_of_nonneg_left hc hC)
  have hround := (Rat.cast_le (K:=ℝ)).mpr (le_rounded (budgetQ n i))
  apply le_trans _ hround
  calc _ ≤ ∑ z∈S,(ordinateMass z*x^(z.re-1))*B := Finset.sum_le_sum (fun z hz =>
              mul_le_mul_of_nonneg_left (hb _ (mem hz).2.1.le (mem hz).2.2) (by unfold ordinateMass; positivity))
       _ ≤ (C*(countCellQ n i:ℝ))*B := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw hB
       _ = _ := by dsimp [budgetQ,B,C,g,G,node,criticalWeight]; push_cast; ring


set_option maxRecDepth 6000 in
private theorem high_profile {t : ℝ} (ht : cutHeight ≤ t) : profile981 t ≤ 0.0011 := by
  have hT : 0 < cutHeight := by norm_num [cutHeight]
  have hp := hT.trans_le ht
  have h1 : (1:ℝ) ≤ t := (by norm_num [cutHeight] : (1:ℝ) ≤ cutHeight).trans ht
  have hfac : boxFactor t ≤ 1.000001^2/(halfWidth*t)^2 := by
    unfold boxFactor
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have hmain : (t+1)*boxFactor t ≤ (2*1.000001^2/halfWidth^2)/cutHeight := by
    calc _ ≤ (2*t)*(1.000001^2/(halfWidth*t)^2) :=
           mul_le_mul (by linarith only [h1]) hfac (boxFactor_nonneg _) (by positivity)
         _ = (2*1.000001^2/halfWidth^2)/t := by field_simp [hp.ne',halfWidth]
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hT ht
  have hlast := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4.1) hT ht
  rw [profile981_eq]
  apply (add_le_add (add_le_add hmain (le_rfl : (1:ℝ)/981 ≤ 1/981)) hlast).trans
  norm_num [halfWidth,cutHeight]

set_option maxRecDepth 6000 in
/-- Full finite-set estimate; the input need not be closed under the zeta symmetries. -/
theorem finite_spectrum {u : ℝ} (hu : 981 ≤ u) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    (∑ z ∈ F, ordinateMass z * exp (u*(z.re-1)) * profile981 |z.im|) ≤ 1.1781e-6 := by
  classical
  have hT : 3 ≤ cutHeight := by norm_num [cutHeight]
  obtain ⟨Z,hZ,_⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 cutHeight (by norm_num) hT
  let f := fun z : ℂ => ordinateMass z * exp (u*(z.re-1)) * profile981 |z.im|
  let G := F.filter (fun z => |z.im| ≤ cutHeight)
  let H := F.filter (fun z => ¬ |z.im| ≤ cutHeight)
  have incl : G ⊆ Z := by
    intro z hz
    obtain ⟨hmem,hgt⟩ := mem_filter.mp hz
    have ⟨ha,hb,hζ⟩ := hF z hmem
    exact (hZ z).mpr ⟨ha,hb,hgt,hζ⟩
  have low : (∑ z ∈ G, f z) ≤ 1.178e-6 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg incl (fun z _ _ =>
      mul_nonneg (mul_nonneg (by unfold ordinateMass; positivity) (exp_pos _).le) (new_profile_nonneg (abs_nonneg z.im)))).trans
    have h  := low_spectrum (exp_pos u) (by simpa using hu) Z hZ
    simpa only [f,Real.rpow_def_of_pos (exp_pos u),Real.log_exp] using h
  have high_mem {z : ℂ} (hz : z ∈ H) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 ∧ cutHeight < |z.im| := by
    obtain ⟨hmem,hnot⟩ := mem_filter.mp hz
    have h := hF z hmem
    exact ⟨h.1,h.2.1,h.2.2,lt_of_not_ge hnot⟩
  have mass := MertensDyadic.tail_mass cutHeight hT H (fun _ hz => high_mem hz)
  have logT : log cutHeight ≤ 70 := by
    rw [show cutHeight = (2:ℝ)^100 by rfl, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have cap : 2*(log cutHeight+5)/cutHeight ≤ 1e-8 :=
    (div_le_div_of_nonneg_right (by linarith only [logT] : 2*(log cutHeight+5) ≤ 150)
      (by norm_num [cutHeight])).trans (by norm_num [cutHeight])
  have tiny : (∑ z ∈ H, f z) ≤ 1e-10 := by
    calc _ ≤ ∑ z ∈ H, ordinateMass z*0.0011 := Finset.sum_le_sum (fun z hz => by
                have h := high_mem hz
                have he : exp (u*(z.re-1)) ≤ 1 := exp_le_one_iff.mpr
                  (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu]) (by linarith only [h.2.1]))
                dsimp only [f]
                apply mul_le_mul (mul_le_of_le_one_right (by unfold ordinateMass; positivity) he)
                  (high_profile h.2.2.2.le) (new_profile_nonneg (abs_nonneg _)) (by unfold ordinateMass; positivity))
         _ = (∑ z ∈ H, ordinateMass z)*0.0011 := by rw [Finset.sum_mul]
         _ ≤ (1e-8:ℝ)*0.0011 := mul_le_mul_of_nonneg_right (mass.trans cap) (by norm_num)
         _ ≤ _ := by norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun z => |z.im| ≤ cutHeight) f
  change (∑ z ∈ G, f z) + (∑ z ∈ H, f z) = ∑ z ∈ F, f z at hsplit
  change (∑ z ∈ F, f z) ≤ _
  linarith only [hsplit,low,tiny]

/-- Entry point for a finite sum of zero terms bounded individually by the profile981. -/
theorem finite_majorant {u : ℝ} (hu : 981 ≤ u) (F : Finset UnconditionalZeroTail.CriticalZero)
    (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h : ∀ z ∈ F, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile981 |z.val.im|) :
    (∑ z ∈ F, f z) ≤ 1.1781e-6 := by
  classical
  let Z := F.image (fun z : UnconditionalZeroTail.CriticalZero => z.val)
  have crit (z : ℂ) (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact w.property
  have hs := finite_spectrum hu Z crit
  dsimp only [Z] at hs
  rw [Finset.sum_image (g:=fun z : UnconditionalZeroTail.CriticalZero => z.val)
    (fun _ _ _ _ he => Subtype.ext he)] at hs
  exact (Finset.sum_le_sum h).trans hs

/-- Summability and the same cap for any nonnegative dominating-error summands. -/
theorem series_majorant {u : ℝ} (hu : 981 ≤ u) (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ z, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile981 |z.val.im|) :
    Summable f ∧ ∑' z, f z ≤ 1.1781e-6 := by
  have hF (F : Finset UnconditionalZeroTail.CriticalZero) := finite_majorant hu F f (fun z _ => h z)
  exact ⟨summable_of_sum_le h0 hF, Real.tsum_le_of_sum_le h0 hF⟩

open MertensBox
theorem new_joint_spectrum {U : ℝ} (hU : 981 ≤ U) :
    Summable (modeWeight U) ∧
    (∑' z,modeWeight U z)+(∑' z,damp U z)/981+4.1*(∑' z,osc U z) ≤ 1.1781e-6 := by
  let f := fun z => modeWeight U z+(1/981)*damp U z+4.1*osc U z
  have h0 : 0 ≤ U := by linarith only [hU]
  have hf (z : CriticalZero) : 0 ≤ f z := by
    dsimp only [f]
    have hd := damp_nonneg U z
    have hm := modeWeight_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    positivity
  have he (z : CriticalZero) : f z ≤ MertensWeightedSecant.ordinateMass z.val *
      exp (U*(z.val.re-1)) * profile981 |z.val.im| := by
    rw [profile981_eq]
    dsimp only [f,modeWeight,osc,damp]
    rw [mul_comm U (z.val.re-1)]
    change _ ≤ mass z*exp ((z.val.re-1)*U)*_
    exact le_of_eq (by ring)
  obtain ⟨hs,hcap⟩ := series_majorant hU f hf he
  have hm := hs.of_nonneg_of_le (modeWeight_nonneg U) (fun z => by
    change modeWeight U z ≤ modeWeight U z+(1/981)*damp U z+4.1*osc U z
    have hd := damp_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    linarith only [hd,ho])
  refine ⟨hm,?_⟩
  have hd := (damp_summable h0).mul_left (1/981)
  have ho := (osc_summable h0).mul_left 4.1
  dsimp only [f] at hcap
  rw [(hm.add hd).tsum_add ho,hm.tsum_add hd,tsum_mul_left,tsum_mul_left] at hcap
  linarith only [hcap]

open GoldbachMertensSource
theorem signed_abel_lower_new {U v : ℝ} (hU : 981≤U) (hUv : U≤v) :
    logRate v + 3*logQ v -
      ((∑' z, damp U z)/981 + 4.1*(∑' z, osc U z) + (4/981+8.4)*exp (-U)) ≤
      v*E₂Λ (exp v) := by
  have hU0 : 0≤U := by linarith
  have hv0 := hU0.trans hUv
  have hv := hU.trans hUv
  have hd := (damp_summable hv0).tsum_le_tsum (damp_antitone hUv) (damp_summable hU0)
  have ho := (osc_summable hv0).tsum_le_tsum (osc_antitone hUv) (osc_summable hU0)
  have he : exp (-v) ≤ exp (-U) := exp_le_exp.mpr (neg_le_neg hUv)
  have hD0 : 0≤∑' z,damp U z := tsum_nonneg (damp_nonneg U)
  have hs : (4*exp (-v)+∑' z,damp v z)/v ≤ (4*exp (-U)+∑' z,damp U z)/981 := by
    exact div_le_div₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hd) (by norm_num) hv
  apply le_trans _ (signed_abel_lower_weights (by linarith only [hv] : 99≤v))
  apply sub_le_sub_left
  linarith only [hs,ho,he]

open MeasureTheory
theorem averaged_error_new {center : ℝ} (hc : 981 ≤ center-2*halfWidth) :
    -(1.1781e-6+1e-25) ≤ boxes halfWidth scaledError 2 center := by
  let U := center-2*halfWidth
  let A := ∑' z,modeWeight U z
  let T := (∑' z,damp U z)/981+4.1*(∑' z,osc U z)
  let R := (4/981+8.4)*exp (-U)
  have hU : 981≤U := hc
  have hh : 0<halfWidth := by norm_num [halfWidth]
  obtain ⟨hs,hjoint⟩ := new_joint_spectrum hU
  have hj : A+T ≤ 1.1781e-6 := by dsimp only [A,T]; linarith only [hjoint]
  have hlog : log 2 ≤ center-((1:ℝ)+1)*halfWidth := by
    linarith only [hc,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hfinite (F : Finset CriticalZero) : |∑ z∈F,(averagedMode halfWidth 2 center z).re| ≤ A := by
    calc _ ≤ ∑ z∈F,|(averagedMode halfWidth 2 center z).re| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ z∈F,modeWeight U z := Finset.sum_le_sum (fun z _ => by
           apply (Complex.abs_re_le_norm _).trans
           simpa only [modeWeight,damp,U,mul_comm (z.val.re-1) (center-2*halfWidth)] using mode_bound center z)
         _ ≤ A := hs.sum_le_tsum F (fun z _ => modeWeight_nonneg U z)
  have hmain := averaged_principal hh 1 center A hlog hfinite
  simp only [Nat.cast_one,one_add_one_eq_two] at hmain
  change |boxes halfWidth (fun v => logRate v+3*logQ v) 2 center| ≤ A+(1/halfWidth+3)*(4*exp (-U)) at hmain
  let f := fun v => logRate v+3*logQ v
  have hfi : OnIntervals f := fun s t => (logRate_integrable s t).add ((logQ_continuous.intervalIntegrable s t).const_mul 3)
  have hci : OnIntervals (fun _ : ℝ => -(T+R)) := fun _ _ => intervalIntegrable_const
  have hbox := boxes_mono hh (fun s t => (hfi s t).add (hci s t)) scaled_error_intervals 2 center (by
    intro v hv
    have huv : U ≤ v := by simpa only [Nat.cast_ofNat,U] using hv.1
    have hm := signed_abel_lower_new hU huv
    change f v + -(T+R) ≤ scaledError v
    dsimp only [T,R,f,scaledError]
    linarith only [hm])
  rw [boxes_add hfi hci,boxes_const hh] at hbox
  have he : exp (-U) ≤ exp (-99) := exp_le_exp.mpr (by linarith only [hU])
  have hre : (1/halfWidth+3)*(4*exp (-U))+R ≤ 1e-25 := by
    apply le_trans _ residual_bound
    dsimp only [R]
    calc _ = (4*(1/halfWidth+3)+4/981+8.4)*exp (-U) := by ring
         _ ≤ (4*(1/halfWidth+3)+4/981+8.4)*exp (-99) := mul_le_mul_of_nonneg_left he (by norm_num [halfWidth])
         _ ≤ 4*exp (-99)*(1/a+3+1/99+2.1) := by dsimp [halfWidth,a]; nlinarith only [exp_pos (-99)]
  change boxes halfWidth f 2 center+(-(T+R)) ≤ _ at hbox
  change |boxes halfWidth f 2 center| ≤ _ at hmain
  calc -(1.1781e-6+1e-25) ≤ -((A+T)+((1/halfWidth+3)*(4*exp (-U))+R)) :=
         neg_le_neg (add_le_add hj hre)
       _ = -(A+(1/halfWidth+3)*(4*exp (-U)))+(-(T+R)) := by ring
       _ ≤ boxes halfWidth f 2 center+(-(T+R)) := add_le_add_left (abs_le.mp hmain).1 _
       _ ≤ _ := hbox

open ExplicitReciprocalTail
private theorem sieve_remainder_982 {L : ℝ} (hL : 982 ≤ L) :
    6*L*(1+0.94*L)^3*exp (-((1-0.94)*L)) ≤ 1e-12 := by
  have hp : 0 < L := by linarith only [hL]
  have hpoly : 6*L*(1+0.94*L)^3 ≤ (6*982^4)*(L/982)^4 := by
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 1+0.94*L)
      (by linarith only [hL] : 1+0.94*L ≤ L) 3
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 6*L by positivity)]
  have hscale : (L/982)^4 ≤ exp (0.06*(L-982)) := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤L/982)
      (show L/982 ≤ exp (L/982-1) by linarith only [add_one_le_exp (L/982-1)]) 4
    calc _ ≤ _ := hh
         _ = exp (4*(L/982-1)) := by rw [←exp_nat_mul]; norm_num
         _ ≤ _ := exp_le_exp.mpr (by linarith only [hL])
  have h60 : (6*982^4:ℝ)*exp (-58) ≤ 1e-12 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
      (by linarith only [exp_one_gt_d9] : (2.7:ℝ)≤exp 1) 58
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith only [he]
  calc _ ≤ ((6*982^4)*(L/982)^4)*exp (-((1-0.94)*L)) :=
           mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
       _ ≤ ((6*982^4)*exp (0.06*(L-982)))*exp (-((1-0.94)*L)) :=
           mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (exp_pos _).le
       _ ≤ (6*982^4)*exp (-58) := by
           rw [mul_assoc, ←exp_add]
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply exp_le_exp.mpr
           linarith
       _ ≤ _ := h60

theorem leak_982 {L y : ℝ} (hL : 982≤L) (hy : y≤L+1.1e-5) :
    L*(primeSum (exp y)-strictSum (exp L)) ≤ 2.128*max (y-L) 0+1e-12 := by
  have hp : 0 < L := by linarith only [hL]
  rcases lt_trichotomy y L with hl|he|hg
  · have h := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr
      (SmoothedMertensTransfer.inclusive_le_strict (exp_pos y).le (exp_lt_exp.mpr hl)))
    exact h.trans (by positivity)
  · subst y
    have h := (strict_endpoints (exp L) (exp_pos L)).2
    have h' := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith only [h]) :
      primeSum (exp L)-strictSum (exp L) ≤ 1/exp L) hp.le
    have hpow : L^6/720 ≤ exp L := by
      convert pow_div_factorial_le_exp L hp.le 6 using 1; norm_num [Nat.factorial]
    have h5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤982) hL 5
    have hr : L/exp L ≤ 1e-12 := by
      apply (div_le_iff₀ (exp_pos _)).mpr
      nlinarith only [hpow,mul_le_mul_of_nonneg_right h5 hp.le,hp]
    simp only [sub_self,max_self,mul_zero,zero_add]
    simpa only [one_div,mul_inv_rev,div_eq_mul_inv] using h'.trans (by simpa only [one_div,div_eq_mul_inv,one_mul] using hr)
  · have h := MertensPrimeWindow.normalized_leak_parameters (α:=0.94) MertensPrimeWindow.sieve_bound
        hp (by norm_num) (sub_pos.mpr hg) (show y-L≤1.1e-5 by linarith only [hy])
        (C:=2.128) (by norm_num) (sieve_remainder_982 hL)
    rw [show L+(y-L)=y by ring] at h
    simpa only [max_eq_left (sub_nonneg.mpr hg.le)] using h


private theorem jensen_point {L y : ℝ} (hL : 0<L) (hy : 0<y) :
    y*log L + (y-L) ≤ y*log y := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hL hy)) hy.le
  rw [log_div hL.ne' hy.ne'] at h
  have he : (L/y-1)*y = L-y := by field_simp
  rw [he] at h
  linarith only [h]

/-- Transfer a signed average of the Mangoldt remainder to the strict prime sum.
The shift d includes zero, and a possible prime exactly at exp L is charged. -/
private theorem from_box_prices {error : ℝ} {k : ℕ} {h L d A B price fee : ℝ} (hh : 0<h) (hL : 100≤L)
    (hd : 0≤d) (hd' : d≤1) (hr : k*h≤1.1e-5)
    (hprice : 0 ≤ price) (hfee : 0 ≤ fee)
    (hleak : ∀ y : ℝ, y ≤ L+1.1e-5 →
      L*(primeSum (exp y)-strictSum (exp L)) ≤ price*max (y-L) 0+fee)
    (hs : -A ≤ boxes h scaledError k (L-d))
    (hm : boxes h (fun y : ℝ => max (y-L) 0) k (L-d) ≤ B)
    (budget : L*(A+d+(1+k*h/L)*(price*B+fee)) ≤ (error:ℝ)*(L-d)) :
    log L+mertensConstant-error/L ≤ strictSum (exp L) := by
  let C := strictSum (exp L)-mertensConstant-log L
  let r := (k:ℝ)*h
  let p := 1+r/L
  let q := fun y : ℝ => max (y-L) 0
  have hLp : 0<L := by linarith only [hL]
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hp : 0≤p := by dsimp [p]; positivity
  have hq (y : ℝ) : 0≤q y := le_max_right _ _
  have hg : Continuous (fun y : ℝ => (C-1)*y+(L+p*fee)+(p*price)*q y) := by
    dsimp [q]; fun_prop
  have hmono := boxes_mono hh scaled_error_intervals (fun a b => hg.intervalIntegrable a b) k (L-d) (by
    intro y hy
    have hlo : 0<y := by dsimp only [r] at hr0; linarith only [hy.1, hL, hd',hr]
    have hhi : y ≤ L+1.1e-5 := by linarith only [hy.2,hd,hr]
    have hp' : y/L ≤ p := by
      apply (div_le_iff₀ hLp).mpr
      dsimp only [p,r]
      rw [add_mul,div_mul_cancel₀ _ hLp.ne',one_mul]
      linarith only [hy.2,hd]
    have hleak := hleak y hhi
    have h1 := mul_le_mul_of_nonneg_left hleak (div_nonneg hlo.le hLp.le)
    have h2 := mul_le_mul_of_nonneg_right hp' (show 0≤price*q y+fee by positivity)
    have he : y/L*(L*(primeSum (exp y)-strictSum (exp L))) = y*(primeSum (exp y)-strictSum (exp L)) := by field_simp
    rw [he] at h1
    change _ ≤ y/L*(price*q y+fee) at h1
    have h3 := h1.trans h2
    have hcomp := WeightedSecondAbel.mangoldt_error_le_prime_error (exp y)
    change E₂Λ (exp y) ≤ primeSum (exp y)-log (log (exp y))-M at hcomp
    rw [log_exp,←ExplicitReciprocalTail.constant_eq] at hcomp
    have h4 := mul_le_mul_of_nonneg_left hcomp hlo.le
    change y*E₂Λ (exp y) ≤ _
    dsimp only [C]
    nlinarith only [h3,h4,jensen_point hLp hlo])
  let T := L+p*fee
  have hlin : boxes h (fun y : ℝ => (C-1)*y+(L+p*fee)+(p*price)*q y) k (L-d) =
      (C-1)*(L-d)+T+(p*price)*boxes h q k (L-d) := by
    have hi : OnIntervals (fun y : ℝ => (C-1)*y) := fun a b =>
      (continuous_const.mul continuous_id).intervalIntegrable a b
    have hqint : OnIntervals (fun y : ℝ => (p*price)*q y) := fun a b =>
      (show Continuous (fun y : ℝ => (p*price)*q y) by dsimp [q]; fun_prop).intervalIntegrable a b
    rw [boxes_add (fun a b => (hi a b).add intervalIntegrable_const) hqint,
      boxes_add hi (fun _ _ => intervalIntegrable_const), boxes_scale, boxes_const hh,boxes_scale]
    change (C-1)*boxes h id k (L-d)+T+_ = _
    rw [boxes_id hh]
  rw [hlin] at hmono
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤p*price by positivity)
  have hm0 : (L-d)*C ≥ -(A+d+p*(price*B+fee)) := by
    dsimp only [T] at hmono
    change _ * boxes h q k (L-d) ≤ _ at hm'
    nlinarith only [hs.trans hmono,hm']
  have hld : 0<L-d := by linarith only [hL,hd']
  have hres := mul_le_mul_of_nonneg_left hm0 hLp.le
  change _ ≤ _ at hres
  have hb : -error ≤ L*C := by
    apply le_of_mul_le_mul_right (a:=L-d) _ hld
    change L*(A+d+p*(price*B+fee)) ≤ _ at budget
    nlinarith only [hres,budget]
  have hlast := (div_le_iff₀ hLp).mpr (show -(error:ℝ) ≤ C*L by linarith only [hb])
  dsimp only [C] at hlast
  rw [neg_div] at hlast
  linarith only [hlast]

theorem strict_of_average {L : ℝ} (hL : 982≤L)
    (ha : -(1.1782e-6:ℝ) ≤ boxes (2.5e-6:ℝ) scaledError 2 L) :
    log L + mertensConstant - 2954e-9/L ≤ strictSum (exp L) := by
  let h : ℝ := 2.5e-6
  have hh : 0<h := by norm_num [h]
  have hp : 0<L := by linarith only [hL]
  apply from_box_prices (k:=2) (h:=h) (d:=0) (A:=1.1782e-6) (B:=h/3)
    (price:=2.128) (fee:=1e-12) hh (by linarith only [hL]) le_rfl (by norm_num)
    (by norm_num [h]) (by norm_num) (by norm_num) (fun _ => leak_982 hL)
  · simpa only [sub_zero,h] using ha
  · have hM := boxes_two_positive hh (by norm_num : (0:ℝ)≤0)
        (by dsimp [h]; norm_num : (0:ℝ)≤2*h) L
    rw [hM]
    norm_num [h]
  · have hfrac : (2:ℝ)*h/L ≤ 1e-8 := (div_le_iff₀ hp).mpr (by dsimp [h]; linarith only [hL])
    have hcost : 0≤2.128*(h/3)+1e-12 := by norm_num [h]
    have he := mul_le_mul_of_nonneg_right (show 1+2*h/L ≤ 1.00000001 by linarith only [hfrac]) hcost
    have hfull : 1.1782e-6+(1+2*h/L)*(2.128*(h/3)+1e-12) ≤ 2954e-9 := by
      calc _ ≤ 1.1782e-6+1.00000001*(2.128*(h/3)+1e-12) := by linarith only [he]
           _ ≤ _ := by norm_num [h]
    simp only [Nat.cast_ofNat,add_zero,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hfull hp.le]


theorem strict_mertens982_strong {x : ℝ} (hx : 0 < x) (hL : 982 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
      ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ)))-2954e-9/log x ≤
      ∑ p ∈ range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  have h := averaged_error_new (center:=log x) (by dsimp [MertensE064.halfWidth]; linarith only [hL])
  simpa only [mertensConstant,strictSum,exp_log hx] using
    strict_of_average hL ((by norm_num : -(1.1782e-6:ℝ) ≤ -(1.1781e-6+1e-25)).trans h)
theorem strict_mertens982 {x : ℝ} (hx : 0 < x) (hL : 982 ≤ log x) :
    log (log x) + (eulerMascheroniConstant +
      ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ)))-2964e-9/log x ≤
      ∑ p ∈ range ⌈x⌉₊ with Nat.Prime p, (1:ℝ)/p := by
  apply le_trans _ (strict_mertens982_strong hx hL)
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by linarith : 0 ≤ log x)) _

end MertensLowerBand981
end

namespace MertensPrimeEndpoints

open Finset Real

noncomputable def reciprocalSum (x : ℝ) : ℝ :=
  ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p

noncomputable def lowerCurve (M c x : ℝ) : ℝ :=
  log (log x) + M - c / log x

theorem curve_mono {c x y : ℝ} (M : ℝ) (hc : 0 ≤ c) (hx : 1 < x) (hxy : x ≤ y) :
    lowerCurve M c x ≤ lowerCurve M c y := by
  have hlog : log x ≤ log y := Real.log_le_log (by linarith) hxy
  have hxlog := Real.log_pos hx
  have hloglog := Real.log_le_log hxlog hlog
  have hquot := div_le_div_of_nonneg_left hc hxlog hlog
  unfold lowerCurve
  linarith

private theorem next_prime_cell (x : ℝ) :
    ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ reciprocalSum x = reciprocalSum p := by
  classical
  obtain ⟨q, hqx, hq⟩ := Nat.exists_infinite_primes ⌈x⌉₊
  have hex : ∃ n : ℕ, n.Prime ∧ x ≤ (n : ℝ) := ⟨q, hq, Nat.ceil_le.mp hqx⟩
  let p := Nat.find hex
  obtain ⟨hp, hxp⟩ := Nat.find_spec hex
  refine ⟨p, hp, hxp, ?_⟩
  unfold reciprocalSum
  congr 1
  ext n
  simp only [mem_filter, mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨hn, hnprime⟩
    exact ⟨lt_of_lt_of_le hn hxp, hnprime⟩
  · rintro ⟨hn, hnprime⟩
    refine ⟨?_, hnprime⟩
    by_contra! hnx
    have hpn : p ≤ n := Nat.find_min' hex ⟨hnprime, hnx⟩
    exact (not_lt_of_ge (Nat.cast_le.mpr hpn)) hn

theorem all_real_iff_primes {a c M : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) :
    (∀ x : ℝ, a < x → lowerCurve M c x ≤ reciprocalSum x) ↔
    (∀ p : ℕ, p.Prime → a < p → lowerCurve M c p ≤ reciprocalSum p) := by
  constructor
  · exact fun h p _ hp => h p hp
  · intro h x hx
    obtain ⟨p,hp,hxp,hs⟩ := next_prime_cell x
    rw [hs]
    exact (curve_mono M hc (ha.trans_lt hx) hxp).trans (h p hp (hx.trans_le hxp))

-- A verified upper tail covers the first prime beyond the cutoff, so no
-- extra value needs to be computed at that real endpoint.
theorem intermediate_iff_primes {a b c M : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c)
    (htail : ∀ x : ℝ, b ≤ x → lowerCurve M c x ≤ reciprocalSum x) :
    (∀ x : ℝ, a < x → lowerCurve M c x ≤ reciprocalSum x) ↔
    (∀ p : ℕ, p.Prime → a < p → (p : ℝ) < b → lowerCurve M c p ≤ reciprocalSum p) := by
  constructor
  · exact fun h p _ hp _ => h p hp
  · intro h
    apply (all_real_iff_primes ha hc).2
    intro p hp hpa
    by_cases hpb : (p : ℝ) < b
    · exact h p hp hpa hpb
    · exact htail p (le_of_not_gt hpb)

end MertensPrimeEndpoints

open Finset Filter MeasureTheory
open scoped Topology Interval

namespace MertensThetaAnchored

noncomputable section

def ceilingError (c t : ℝ) : ℝ := c * t / Real.log t

private def kernel (c t : ℝ) : ℝ :=
  ceilingError c t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)

private def primitive (c t : ℝ) : ℝ := (-c) / Real.log t - (c / 2) / Real.log t ^ 2

private theorem deriv_primitive (c t : ℝ) (ht : 1 < t) :
    HasDerivAt (primitive c) (kernel c t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog := (Real.log_pos ht).ne'
  have hder := Real.hasDerivAt_log ht0
  have h₁ := (hasDerivAt_const t (-c)).div hder hlog
  have h₂ := (hasDerivAt_const t (c / 2)).div (hder.pow 2) (pow_ne_zero _ hlog)
  convert h₁.sub h₂ using 1 <;> first | rfl | (unfold kernel ceilingError; simp only [Pi.pow_apply]; field_simp; ring)

private theorem integral_kernel (c : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, kernel c t) = primitive c b - primitive c a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact deriv_primitive c t (ha.trans_le ht.1)
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have ht1 := ha.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog := (Real.log_pos ht1).ne'
    unfold kernel ceilingError
    fun_prop (disch := first | assumption | positivity)

private theorem abel_bound_precise {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hθ : ∀ t ∈ Set.Icc a b, |GoldbachMertensSum.theta t - t| ≤ ceilingError c t) :
    |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
       (Real.log (Real.log b) - Real.log (Real.log a))| ≤
        c / Real.log a + (3 * c / 2) / Real.log a ^ 2 + (c / (2 * Real.log b ^ 2) - c / Real.log b) := by
  have ha1 : 1 < a := by linarith
  have hb1 := ha1.trans_le hab
  have ha0 := (zero_lt_one.trans ha1).ne'
  have hb0 := (zero_lt_one.trans hb1).ne'
  have hla := Real.log_pos ha1
  have hlb := Real.log_pos hb1
  have he : ContinuousOn (ceilingError c) (Set.Icc a b) := by
    intro t ht
    have ht1 := ha1.trans_le ht.1
    have hlogt := (Real.log_pos ht1).ne'
    have ht0 : t ≠ 0 := by linarith
    unfold ceilingError
    fun_prop (disch := assumption)
  have h := Conjectures.Goldbach.MertensAbelBridge a b (ceilingError c) ha hab he hθ
  apply h.trans
  change _ + _ + (∫ t in a..b, kernel c t) ≤ _
  rw [integral_kernel c ha1 hab]
  apply le_of_eq
  unfold ceilingError primitive
  field_simp [hla.ne', hlb.ne']
  ring

def inclusive (t : ℝ) : ℝ := ∑ p ∈ (range (⌊t⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p

private theorem inclusive_sub {a b : ℝ} (hab : a ≤ b) :
    inclusive b - inclusive a = ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  have hI : Ioc ⌊a⌋₊ ⌊b⌋₊ = Ico (⌊a⌋₊ + 1) (⌊b⌋₊ + 1) := by ext p; simp
  simp only [inclusive, hI, sum_filter]
  exact (sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.floor_mono hab))).symm

private theorem finite_margin {A : ℝ} (hlo : 30 ≤ A) (hhi : A ≤ 982) :
    2954e-9/982 + 2.8e-6/A + (3*2.8e-6/2)/A^2 +
      (2.8e-6/(2*982^2)-2.8e-6/982) ≤ 2964e-9/A := by
  have hp : 0 < A := by linarith
  field_simp [hp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]

theorem of_finite_theta {B : ℝ}
    (anchor : Real.log (Real.log (Real.exp 982)) + B - 2954e-9 / Real.log (Real.exp 982) ≤
      ∑ p ∈ (range ⌈Real.exp 982⌉₊).filter Nat.Prime, (1 : ℝ) / p)
    (hθ : ∀ t : ℝ, (10 : ℝ)^15 < t → t ≤ Real.exp 982 →
      |GoldbachMertensSum.theta t - t| ≤ ceilingError 2.8e-6 t)
    {x : ℝ} (hx : (10 : ℝ)^15 < x) (h982 : Real.log x ≤ 982) :
    Real.log (Real.log x) + B - 2964e-9 / Real.log x ≤
      ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hcont : ContinuousAt (fun t : ℝ => Real.log (Real.log t) + B - 2964e-9 / Real.log t) x := by
    fun_prop (disch := positivity)
  apply le_of_tendsto (hcont.tendsto.mono_left (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds))
  filter_upwards [Ioo_mem_nhdsLT hx] with a ha
  have hapos : 0 < a := by linarith [ha.1]
  have hloga : 30 ≤ Real.log a := by
    apply (Real.le_log_iff_exp_le hapos).mpr
    calc
      Real.exp 30 = Real.exp 1 ^ (30 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ (30 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ a := (by norm_num : (3 : ℝ)^30 ≤ 10^15).trans ha.1.le
  have hloga' : Real.log a ≤ 982 := (Real.log_le_log hapos ha.2.le).trans h982
  have hab : a ≤ Real.exp 982 := (Real.log_le_iff_le_exp hapos).mp (by linarith)
  have h := abel_bound_precise (by linarith [ha.1] : 2 ≤ a) hab
    (fun t ht => hθ t (ha.1.trans_le ht.1) ht.2)
  rw [← inclusive_sub hab, Real.log_exp] at h
  have hcost := finite_margin hloga hloga'
  have hpre : (∑ p ∈ (range ⌈Real.exp 982⌉₊).filter Nat.Prime, (1 : ℝ) / p) ≤ inclusive (Real.exp 982) := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (range_mono (Nat.ceil_le_floor_add_one _))
    · intro p _ _
      positivity
  have hright := anchor.trans hpre
  rw [Real.log_exp] at hright
  have hclosed : Real.log (Real.log a) + B - 2964e-9 / Real.log a ≤ inclusive a := by
    linarith [(le_abs_self _).trans h]
  apply hclosed.trans
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (range_mono (Nat.floor_lt_ceil_of_lt_of_pos ha.2 hx0))
  · intro p _ _
    positivity

theorem frozen_lower_of_finite_theta
    (upper : ∀ x : ℝ, 0 < x → 982 ≤ Real.log x →
      Real.log (Real.log x) + (Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) -
        2954e-9 / Real.log x ≤ ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / p)
    (hθ : ∀ t : ℝ, (10 : ℝ)^15 < t → t ≤ Real.exp 982 →
      |GoldbachMertensSum.theta t - t| ≤ ceilingError 2.8e-6 t) :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) := by
  dsimp only
  intro x hx
  rcases le_total (Real.log x) 982 with h | h
  · apply of_finite_theta (upper _ (Real.exp_pos _) (by rw [Real.log_exp])) hθ hx h
  · apply le_trans _ (upper x (by linarith) h)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by linarith : 0 ≤ Real.log x)) _

private theorem theta_envelope_at {t : ℝ} (ht : (10 : ℝ)^15 < t)
    (initial : t ≤ 10^19 → |GoldbachMertensSum.theta t - t| ≤ 1.95 * Real.sqrt t)
    (middle : (10 : ℝ)^19 < t → Real.log t ≤ 100 →
      |GoldbachMertensSum.theta t - t| ≤ 2.3e-8 * t)
    (tail : 100 < Real.log t →
      |GoldbachMertensSum.theta t - t| ≤ 0.024334 * t / Real.log t ^ 3) :
    |GoldbachMertensSum.theta t - t| ≤ ceilingError 2.8e-6 t := by
  have ht0 : 0 < t := by linarith
  have hlog := Real.log_pos (by linarith : 1 < t)
  unfold ceilingError
  rcases le_or_gt t ((10 : ℝ)^19) with hsmall | hlarge
  · apply (initial hsmall).trans
    have h45 : (10 : ℝ)^19 ≤ Real.exp 45 := by
      calc
        _ ≤ (2.7 : ℝ) ^ (45 : ℕ) := by norm_num
        _ ≤ Real.exp 1 ^ (45 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = Real.exp 45 := by rw [← Real.exp_nat_mul]; norm_num
    have hl45 : Real.log t ≤ 45 := (Real.log_le_iff_le_exp ht0).mpr (hsmall.trans h45)
    have hs := Real.sqrt_nonneg t
    have hs2 := Real.sq_sqrt ht0.le
    have hS : 31500000 ≤ Real.sqrt t := by nlinarith
    apply (le_div_iff₀ hlog).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl45) hs, mul_nonneg (sub_nonneg.mpr hS) hs]
  · rcases le_or_gt (Real.log t) 100 with h100 | h100
    · apply (middle hlarge h100).trans
      apply (le_div_iff₀ hlog).mpr
      nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr h100)]
    · apply (tail h100).trans
      have h1 : 0.024334 ≤ 2.8e-6 * Real.log t ^ 2 := by nlinarith [sq_nonneg (Real.log t - 100)]
      apply (div_le_div_iff₀ (pow_pos hlog 3) hlog).mpr
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht0.le) hlog.le]

theorem theta_envelope_from_three_finite_ranges
    (initial : ∀ t : ℝ, (10 : ℝ)^15 < t → t ≤ 10^19 →
      |GoldbachMertensSum.theta t - t| ≤ 1.95 * Real.sqrt t)
    (middle : ∀ t : ℝ, (10 : ℝ)^19 < t → Real.log t ≤ 100 →
      |GoldbachMertensSum.theta t - t| ≤ 2.3e-8 * t)
    (upper : ∀ t : ℝ, (10 : ℝ)^15 < t → 100 < Real.log t → t ≤ Real.exp 982 →
      |GoldbachMertensSum.theta t - t| ≤ 0.024334 * t / Real.log t ^ 3)
    {t : ℝ} (ht : (10 : ℝ)^15 < t) (hb : t ≤ Real.exp 982) :
    |GoldbachMertensSum.theta t - t| ≤ ceilingError 2.8e-6 t :=
  theta_envelope_at ht (initial t ht) (middle t) (fun hl => upper t ht hl hb)

end

end MertensThetaAnchored

namespace MertensReceipt

open MertensPrimeEndpoints

noncomputable def primeConstant : ℝ :=
  Real.eulerMascheroniConstant + ∑' p : Nat.Primes,
    (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))

theorem frozen_iff_middle_primes :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) ↔
    ∀ p : ℕ, p.Prime → (10 : ℝ)^15 < p → (p : ℝ) < Real.exp 982 →
      lowerCurve primeConstant 2964e-9 p ≤ reciprocalSum p := by
  change (∀ x : ℝ, (10 : ℝ)^15 < x → lowerCurve primeConstant 2964e-9 x ≤ reciprocalSum x) ↔ _
  apply intermediate_iff_primes (by norm_num) (by norm_num)
  intro x hx
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  exact MertensLowerBand981.strict_mertens982 hxpos ((Real.le_log_iff_exp_le hxpos).mpr hx)

-- The three estimates are from Lichtman and Pomerance, Proposition 2.1,
-- and Axler, Proposition 1. Their analytic proofs are still required here.
theorem frozen_of_chebyshev_estimates
    (initial : ∀ t : ℝ, (10 : ℝ)^15 < t → t ≤ 10^19 →
      |GoldbachMertensSum.theta t - t| ≤ 1.95 * Real.sqrt t)
    (middle : ∀ t : ℝ, (10 : ℝ)^19 < t → Real.log t ≤ 100 →
      |GoldbachMertensSum.theta t - t| ≤ 2.3e-8 * t)
    (tail : ∀ t : ℝ, (10 : ℝ)^15 < t → 100 < Real.log t → t ≤ Real.exp 982 →
      |GoldbachMertensSum.theta t - t| ≤ 0.024334 * t / Real.log t ^ 3) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  apply MertensThetaAnchored.frozen_lower_of_finite_theta
  · exact fun _ hx hL => MertensLowerBand981.strict_mertens982_strong hx hL
  · exact fun _ ht hb => MertensThetaAnchored.theta_envelope_from_three_finite_ranges initial middle tail ht hb

end MertensReceipt

-- Four logarithmic box averages give recurring intervals on which the strict lower bound holds.
noncomputable section
namespace MertensLogWindows
open Real Finset MertensCountedBand MertensWeightedSecant

def criticalWeightQ : ℚ := 1 / 2 ^ 150
noncomputable def criticalWeight : ℝ := criticalWeightQ
theorem criticalWeight_eq : criticalWeight = 1 / (2 : ℝ) ^ 150 := by
  norm_num [criticalWeight, criticalWeightQ]

def bandDenQ (n : ℕ) : ℚ :=
  if 80 ≤ n then max 2 ((636 / 100) * (logCapQ n - 24 / 10)) else MertensOffsetBand.bandDenQ n

def weightQ (K : ℕ) (n : ℕ) : ℚ := countCapQ n*(MertensOffsetBand.decayQ K (bandDenQ n)+criticalWeightQ)/2

noncomputable def off (K : ℕ) (n : ℕ) : ℝ := MertensOffsetBand.decayQ K (bandDenQ n)
noncomputable def weight (K : ℕ) (n : ℕ) : ℝ := weightQ K n

theorem weight_eq (K n : ℕ) : weight K n = countCap n*(off K n+criticalWeight)/2 := by
  simp [weight,weightQ,countCap,off,criticalWeight]

theorem high_den (n : ℕ) (hn : 80 ≤ n) : (bandDenQ n : ℝ) =
    max 2 ((636 / 100) * (logCap n - 24 / 10)) := by
  simp [bandDenQ,hn,logCap]

private def rounded (q : ℚ) : ℚ := (⌈q*10^25⌉ : ℤ)/(10^25 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).2 (Int.le_ceil _)

def multiplierQ220 (n : ℕ) : ℚ :=
  (upperQ n + 1) * (8 / gridQ n)^4 + 1/220 + (41/10)/gridQ n
noncomputable def multiplier220 (n : ℕ) : ℝ := multiplierQ220 n
noncomputable def profile220 (t : ℝ) : ℝ := (t+1)*(8/t)^4 + 1/220 + 4.1/t

private theorem new_profile_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ profile220 t := by
  unfold profile220
  positivity

private theorem new_profile_le {n : ℕ} (hn : n ∈ Ico 16 800) {t : ℝ}
    (hg : grid n ≤ t) (hG : t ≤ upper n) : profile220 t ≤ multiplier220 n := by
  have hgp : 0 < grid n := by linarith only [grid_ge_four hn]
  have he : multiplier220 n = (upper n+1)*(8/grid n)^4+1/220+4.1/grid n := by
    unfold multiplier220 multiplierQ220 upper grid
    push_cast
    norm_num
  rw [he]
  unfold profile220
  have ht : 0 < t := hgp.trans_le hg
  have hu := ht.trans_le hG
  gcongr
set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_joint :
    (∑ n ∈ Finset.Ico 16 800, rounded (weightQ 220 n * multiplierQ220 n)) ≤
      (26/10^7 : ℚ) := by
  decide +kernel
private theorem joint_sum :
    (∑ n ∈ Finset.Ico 16 800, weight 220 n * multiplier220 n) ≤ (2.6e-6 : ℝ) := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Finset.Ico 16 800) =>
    le_rounded (weightQ 220 n * multiplierQ220 n))).trans rounded_joint
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  change (∑ n ∈ Finset.Ico 16 800, (weightQ 220 n:ℝ)*(multiplierQ220 n:ℝ)) ≤ _
  convert hr using 1
  norm_num
private theorem on_bound {x b : ℝ} (hx : 0 < x) (hL : 220 ≤ log x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ criticalWeight := by
  have hl := mul_le_mul_of_nonneg_right hb (show 0≤log x by linarith)
  have h : log x*(b-1) ≤ -(150*log 2) := by linarith only [hl,hL,log_two_lt_d9]
  rw [rpow_def_of_pos hx,criticalWeight_eq]
  apply (exp_le_exp.mpr h).trans_eq
  rw [exp_neg,show 150*log 2=(150:ℕ)*log 2 by norm_num,exp_nat_mul,
    exp_log (by norm_num : 0<(2:ℝ)),one_div]

private theorem off_bound {x : ℝ} (hx : 0 < x) (hL : 220 ≤ log x) (n : ℕ)
    (z : ℂ) (ha : 0 < z.re) (hb : z.re < 1) (hz : riemannZeta z = 0)
    (hlo : grid n < |z.im|) (hi : |z.im| ≤ upper n) : x^(z.re-1) ≤ off 220 n := by
  have h₀ := zero_height_four z ⟨ha,hb,hz⟩
  have hlog := (log_le_log (by linarith : 0 < |z.im|) hi).trans (log_upper_le n)
  by_cases hn : 80 ≤ n
  · have hgrid : (1000 : ℝ) ≤ grid n := by
      calc
        1000 ≤ grid 80 := by norm_num [grid_eq, show Nat.mod 80 8 = 0 from rfl]
        _ ≤ grid n := grid_mono hn
    have ht : (1000 : ℝ) ≤ |z.im| := hgrid.trans hlo.le
    have hxi := Task75a92d36Impl.ZfrModA.riemannXi_eq_zero_of_riemannZeta_eq_zero ha hb hz
    have gap := Task75a92d36Impl.ZfrModA.zeta_zero_free_region_high hxi ht
    have h4 := log_le_log (by norm_num : (0:ℝ) < (2:ℝ)^4)
      (show (2:ℝ)^4 ≤ |z.im| by norm_num at ht ⊢; linarith)
    rw [log_pow] at h4
    norm_num at h4
    have hp : 0 < (636/100:ℝ)*(log |z.im|-24/10) := by
      apply mul_pos (by norm_num)
      rw [Real.log_abs]
      linarith only [h4,log_two_gt_d9]
    have hden : (636/100:ℝ)*(log |z.im|-24/10) ≤ (bandDenQ n:ℝ) := by
      rw [high_den n hn]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog _) (by norm_num)).trans (le_max_right _ _)
    have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
    apply MertensOffsetBand.power_decay hx 220 hL (bandDenQ n) hd
    linarith only [gap,one_div_le_one_div_of_le hp hden]
  · have he : bandDenQ n = MertensOffsetBand.bandDenQ n := by simp [bandDenQ,hn]
    have hden : max 2 (9.7*(log |z.im|-1.43)) ≤ (bandDenQ n:ℝ) := by
      rw [he]; change _ ≤ MertensOffsetBand.bandDen n
      rw [MertensOffsetBand.bandDen_eq]; gcongr
    have hp : 0 < max 2 (9.7*(log |z.im|-1.43)) :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hd : 0 < bandDenQ n := (Rat.cast_pos (K:=ℝ)).mp (hp.trans_le hden)
    apply MertensOffsetBand.power_decay hx 220 hL (bandDenQ n) hd
    exact (MertensStechkin.zeta_region_offset ha hb hz).trans
      (sub_le_sub_left (one_div_le_one_div_of_le hp hden) 1)

private theorem sum_majorant {x : ℝ} (hx : 0 < x) (hL : 220 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) (f : ℂ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ n ∈ Finset.Ico 16 800, 0 ≤ B n)
    (hle : ∀ n ∈ Finset.Ico 16 800, ∀ z ∈ band Z (grid n) (upper n), f z ≤ B n) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*f z) ≤
      ∑ n ∈ Finset.Ico 16 800, weight 220 n*B n := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply sum_bands Z grid _ _ (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
  have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
    obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
    exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
  have hc' : ∑ z∈F, ordinateMass z ≤ countCap n := by
    rw [countCap_eq]
    exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
  have hp := paired_band_bound Z hZ (grid n) (upper n) x (off 220 n) criticalWeight
    (fun z hz => off_bound hx hL n z (crit (mem hz).1).1 (crit (mem hz).1).2.1
      (crit (mem hz).1).2.2 (mem hz).2.1 (mem hz).2.2)
    (fun _ _ hβ => on_bound hx hL hβ)
  have hcoef : 0 ≤ (off 220 n+criticalWeight)/2 := by
    dsimp [off,MertensOffsetBand.decayQ,criticalWeight,criticalWeightQ]
    positivity
  have hmass : ∑ z∈F, ordinateMass z*x^(z.re-1) ≤ weight 220 n := by
    rw [weight_eq]
    apply hp.trans
    have hm := mul_le_mul_of_nonneg_left hc' hcoef
    linarith only [hm]
  calc
    _ ≤ ∑ z∈F, (ordinateMass z*x^(z.re-1))*B n := by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_left (hle n hn z hz) (by unfold ordinateMass; positivity)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hmass (hB n hn)

open MertensE064
private theorem low_spectrum {x : ℝ} (hx : 0 < x) (hL : 220 ≤ log x)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)*profile220 |z.im|) ≤ 2.6e-6 := by
  apply (sum_majorant hx hL Z hZ _ multiplier220 (fun n hn => ?_) (fun n hn z hz => ?_)).trans joint_sum
  · exact (new_profile_nonneg (t:=grid n) (by linarith only [grid_ge_four hn])).trans
      (new_profile_le hn le_rfl (grid_le_upper n))
  · exact new_profile_le hn (Finset.mem_filter.mp hz).2.1.le (Finset.mem_filter.mp hz).2.2

private theorem high_profile {t : ℝ} (ht : cutHeight ≤ t) : profile220 t ≤ 0.1 := by
  have h100 : (100:ℝ) ≤ t := (by norm_num [cutHeight] : (100:ℝ) ≤ cutHeight).trans ht
  have hp : 0 < t := by linarith
  have hm : (t+1)*(8/t)^4 ≤ 8192/100^3 := by
    calc _ ≤ (2*t)*(8/t)^4 := by gcongr; linarith
         _ = 8192/t^3 := by field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) h100 3)
  have hr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4.1) (by norm_num : (0:ℝ)<100) h100
  unfold profile220
  linarith only [hm,hr]

set_option maxRecDepth 6000 in
/-- Full finite-set estimate; the input need not be closed under the zeta symmetries. -/
theorem finite_spectrum {u : ℝ} (hu : 220 ≤ u) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    (∑ z ∈ F, ordinateMass z * exp (u*(z.re-1)) * profile220 |z.im|) ≤ 2.61e-6 := by
  classical
  have hT : 3 ≤ cutHeight := by norm_num [cutHeight]
  obtain ⟨Z,hZ,_⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 cutHeight (by norm_num) hT
  let f := fun z : ℂ => ordinateMass z * exp (u*(z.re-1)) * profile220 |z.im|
  let G := F.filter (fun z => |z.im| ≤ cutHeight)
  let H := F.filter (fun z => ¬ |z.im| ≤ cutHeight)
  have incl : G ⊆ Z := by
    intro z hz
    obtain ⟨hmem,hgt⟩ := mem_filter.mp hz
    have ⟨ha,hb,hζ⟩ := hF z hmem
    exact (hZ z).mpr ⟨ha,hb,hgt,hζ⟩
  have low : (∑ z ∈ G, f z) ≤ 2.6e-6 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg incl (fun z _ _ =>
      mul_nonneg (mul_nonneg (by unfold ordinateMass; positivity) (exp_pos _).le) (new_profile_nonneg (abs_nonneg z.im)))).trans
    have h  := low_spectrum (exp_pos u) (by simpa using hu) Z hZ
    simpa only [f,Real.rpow_def_of_pos (exp_pos u),Real.log_exp] using h
  have high_mem {z : ℂ} (hz : z ∈ H) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 ∧ cutHeight < |z.im| := by
    obtain ⟨hmem,hnot⟩ := mem_filter.mp hz
    have h := hF z hmem
    exact ⟨h.1,h.2.1,h.2.2,lt_of_not_ge hnot⟩
  have mass := MertensDyadic.tail_mass cutHeight hT H (fun _ hz => high_mem hz)
  have logT : log cutHeight ≤ 70 := by
    rw [show cutHeight = (2:ℝ)^100 by rfl, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have cap : 2*(log cutHeight+5)/cutHeight ≤ 1e-8 :=
    (div_le_div_of_nonneg_right (by linarith only [logT] : 2*(log cutHeight+5) ≤ 150)
      (by norm_num [cutHeight])).trans (by norm_num [cutHeight])
  have tiny : (∑ z ∈ H, f z) ≤ 1e-9 := by
    calc _ ≤ ∑ z ∈ H, ordinateMass z*0.1 := Finset.sum_le_sum (fun z hz => by
                have h := high_mem hz
                have he : exp (u*(z.re-1)) ≤ 1 := exp_le_one_iff.mpr
                  (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu]) (by linarith only [h.2.1]))
                dsimp only [f]
                apply mul_le_mul (mul_le_of_le_one_right (by unfold ordinateMass; positivity) he)
                  (high_profile h.2.2.2.le) (new_profile_nonneg (abs_nonneg _)) (by unfold ordinateMass; positivity))
         _ = (∑ z ∈ H, ordinateMass z)*0.1 := by rw [Finset.sum_mul]
         _ ≤ (1e-8:ℝ)*0.1 := mul_le_mul_of_nonneg_right (mass.trans cap) (by norm_num)
         _ ≤ _ := by norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun z => |z.im| ≤ cutHeight) f
  change (∑ z ∈ G, f z) + (∑ z ∈ H, f z) = ∑ z ∈ F, f z at hsplit
  change (∑ z ∈ F, f z) ≤ _
  linarith only [hsplit,low,tiny]

/-- Entry point for a finite sum of zero terms bounded individually by the profile220. -/
theorem finite_majorant {u : ℝ} (hu : 220 ≤ u) (F : Finset UnconditionalZeroTail.CriticalZero)
    (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h : ∀ z ∈ F, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile220 |z.val.im|) :
    (∑ z ∈ F, f z) ≤ 2.61e-6 := by
  classical
  let Z := F.image (fun z : UnconditionalZeroTail.CriticalZero => z.val)
  have crit (z : ℂ) (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact w.property
  have hs := finite_spectrum hu Z crit
  dsimp only [Z] at hs
  rw [Finset.sum_image (g:=fun z : UnconditionalZeroTail.CriticalZero => z.val)
    (fun _ _ _ _ he => Subtype.ext he)] at hs
  exact (Finset.sum_le_sum h).trans hs

/-- Summability and the same cap for any nonnegative dominating-error summands. -/
theorem series_majorant {u : ℝ} (hu : 220 ≤ u) (f : UnconditionalZeroTail.CriticalZero → ℝ)
    (h0 : ∀ z, 0 ≤ f z)
    (h : ∀ z, f z ≤ ordinateMass z.val * exp (u*(z.val.re-1)) * profile220 |z.val.im|) :
    Summable f ∧ ∑' z, f z ≤ 2.61e-6 := by
  have hF (F : Finset UnconditionalZeroTail.CriticalZero) := finite_majorant hu F f (fun z _ => h z)
  exact ⟨summable_of_sum_le h0 hF, Real.tsum_le_of_sum_le h0 hF⟩

open MertensBox
noncomputable def wideMode (u : ℝ) (z : CriticalZero) : ℝ :=
  damp u z * (|z.val.im|+1) * (8/|z.val.im|)^4
private theorem wideMode_nonneg (u : ℝ) (z : CriticalZero) : 0 ≤ wideMode u z := by
  unfold wideMode
  have := damp_nonneg u z
  positivity

private theorem multiplier_bound (z : CriticalZero) :
    ‖MertensBox.multiplier (1/4 : ℝ) (z.val-1)‖ ≤ 2/((1/4 : ℝ)*|z.val.im|) := by
  have cosh_width : Real.cosh (1/4) ≤ 2 := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (by norm_num : (1/4:ℝ) ≤ 1)
    have h' := Real.exp_le_one_iff.mpr (by norm_num : -(1/4:ℝ) ≤ 0)
    linarith only [h,h',Real.exp_one_lt_three]
  let w := (z.val-1)*((1/4 : ℝ):ℂ)
  have hp : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hr : |w.re| ≤ |(1/4 : ℝ)| := by
    simp only [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,Complex.one_re,abs_mul]
    have hh : |z.val.re-1| ≤ 1 := abs_le.mpr ⟨by linarith only [z.property.1],by linarith only [z.property.2.1]⟩
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (one_mul _)
  have hn : ‖Complex.sinh w‖ ≤ 2 := by
    calc _ = ‖Complex.exp w-Complex.exp (-w)‖/2 := by rw [Complex.sinh,norm_div]; norm_num
         _ ≤ (‖Complex.exp w‖+‖Complex.exp (-w)‖)/2 := by gcongr; exact norm_sub_le ..
         _ = Real.cosh w.re := by rw [Real.cosh_eq,Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
         _ ≤ _ := (Real.cosh_le_cosh.mpr hr).trans cosh_width
  have hd : (1/4 : ℝ)*|z.val.im| ≤ ‖w‖ := by
    change _ ≤ ‖(z.val-1)*((1/4 : ℝ):ℂ)‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : 0<(1/4 : ℝ)), mul_comm ‖z.val-1‖ (1/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (z.val-1)) (by norm_num)
  change ‖Complex.sinh w / w‖ ≤ _
  rw [norm_div]
  exact div_le_div₀ (by norm_num) hn (mul_pos (by norm_num : 0<(1/4 : ℝ)) hp) hd

private theorem wide_mode_bound (center : ℝ) (z : CriticalZero) :
    ‖averagedMode (1/4) 4 center z‖ ≤ wideMode (center-1) z := by
  let w := z.val-1
  have hp : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hm : ‖MertensBox.multiplier (1/4) w‖ ≤ 8/|z.val.im| := by
    exact (multiplier_bound z).trans_eq (by field_simp; ring)
  have hc : ‖(z.val+2)*amp z‖ ≤ mass z*(|z.val.im|+1) := by
    apply (coeff_bound z).trans_eq
    unfold mass
    field_simp [hp.ne']
  have he : ‖Complex.exp (w*(center:ℂ))‖ ≤ Real.exp ((z.val.re-1)*(center-1)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [w, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.sub_re,Complex.one_re]
    nlinarith only [z.property.2.1]
  unfold averagedMode wideMode damp
  have hz := mass_nonneg z
  rw [show z.val-1=w by rfl, mul_assoc _ (MertensBox.multiplier _ _ ^ 4), norm_mul, norm_mul (MertensBox.multiplier _ _ ^ 4), norm_pow]
  calc _ ≤ (mass z*(|z.val.im|+1))*((8/|z.val.im|)^4*Real.exp ((z.val.re-1)*(center-1))) := by gcongr
       _ = _ := by ring

theorem new_joint_spectrum {U : ℝ} (hU : 220 ≤ U) :
    Summable (wideMode U) ∧
    (∑' z,wideMode U z)+(∑' z,damp U z)/220+4.1*(∑' z,osc U z) ≤ 2.61e-6 := by
  let f := fun z => wideMode U z+(1/220)*damp U z+4.1*osc U z
  have h0 : 0 ≤ U := by linarith only [hU]
  have hf (z : CriticalZero) : 0 ≤ f z := by
    dsimp only [f]
    have hd := damp_nonneg U z
    have hm := wideMode_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    positivity
  have he (z : CriticalZero) : f z ≤ MertensWeightedSecant.ordinateMass z.val *
      exp (U*(z.val.re-1)) * profile220 |z.val.im| := by
    unfold profile220
    dsimp only [f,wideMode,osc,damp]
    rw [mul_comm U (z.val.re-1)]
    change _ ≤ mass z*exp ((z.val.re-1)*U)*_
    exact le_of_eq (by ring)
  obtain ⟨hs,hcap⟩ := series_majorant hU f hf he
  have hm := hs.of_nonneg_of_le (wideMode_nonneg U) (fun z => by
    change wideMode U z ≤ wideMode U z+(1/220)*damp U z+4.1*osc U z
    have hd := damp_nonneg U z
    have ho : 0 ≤ osc U z := div_nonneg hd (abs_nonneg _)
    linarith only [hd,ho])
  refine ⟨hm,?_⟩
  have hd := (damp_summable h0).mul_left (1/220)
  have ho := (osc_summable h0).mul_left 4.1
  dsimp only [f] at hcap
  rw [(hm.add hd).tsum_add ho,hm.tsum_add hd,tsum_mul_left,tsum_mul_left] at hcap
  linarith only [hcap]

open GoldbachMertensSource
theorem signed_abel_lower_new {U v : ℝ} (hU : 220≤U) (hUv : U≤v) :
    logRate v + 3*logQ v -
      ((∑' z, damp U z)/220 + 4.1*(∑' z, osc U z) + (4/220+8.4)*exp (-U)) ≤
      v*E₂Λ (exp v) := by
  have hU0 : 0≤U := by linarith
  have hv0 := hU0.trans hUv
  have hv := hU.trans hUv
  have hd := (damp_summable hv0).tsum_le_tsum (damp_antitone hUv) (damp_summable hU0)
  have ho := (osc_summable hv0).tsum_le_tsum (osc_antitone hUv) (osc_summable hU0)
  have he : exp (-v) ≤ exp (-U) := exp_le_exp.mpr (neg_le_neg hUv)
  have hD0 : 0≤∑' z,damp U z := tsum_nonneg (damp_nonneg U)
  have hs : (4*exp (-v)+∑' z,damp v z)/v ≤ (4*exp (-U)+∑' z,damp U z)/220 := by
    exact div_le_div₀ (by positivity)
      (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) hd) (by norm_num) hv
  apply le_trans _ (signed_abel_lower_weights (by linarith only [hv] : 99≤v))
  apply sub_le_sub_left
  linarith only [hs,ho,he]

open MeasureTheory
theorem averaged_error_new {center : ℝ} (hc : 220 ≤ center-1) :
    -(2.61e-6+1e-25) ≤ boxes (1/4:ℝ) scaledError 4 center := by
  let U := center-1
  let A := ∑' z,wideMode U z
  let T := (∑' z,damp U z)/220+4.1*(∑' z,osc U z)
  let R := (4/220+8.4)*exp (-U)
  have hU : 220≤U := hc
  have hh : 0<(1/4:ℝ) := by norm_num
  obtain ⟨hs,hjoint⟩ := new_joint_spectrum hU
  have hj : A+T ≤ 2.61e-6 := by dsimp only [A,T]; linarith only [hjoint]
  have hlog : log 2 ≤ center-((3:ℝ)+1)*(1/4:ℝ) := by
    linarith only [hc,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have hfinite (F : Finset CriticalZero) : |∑ z∈F,(averagedMode (1/4:ℝ) 4 center z).re| ≤ A := by
    calc _ ≤ ∑ z∈F,|(averagedMode (1/4:ℝ) 4 center z).re| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ z∈F,wideMode U z := Finset.sum_le_sum (fun z _ => by
           apply (Complex.abs_re_le_norm _).trans
           simpa only [wideMode,damp,U,mul_comm (z.val.re-1) (center-1)] using wide_mode_bound center z)
         _ ≤ A := hs.sum_le_tsum F (fun z _ => wideMode_nonneg U z)
  have hmain := averaged_principal hh 3 center A hlog hfinite
  norm_num only [Nat.add_one_sub_one, Nat.reduceAdd, Nat.cast_ofNat] at hmain
  rw [show (7:ℝ) = 1/(1/4:ℝ)+3 by norm_num] at hmain
  let f := fun v => logRate v+3*logQ v
  have hfi : OnIntervals f := fun s t => (logRate_integrable s t).add ((logQ_continuous.intervalIntegrable s t).const_mul 3)
  have hci : OnIntervals (fun _ : ℝ => -(T+R)) := fun _ _ => intervalIntegrable_const
  have hbox := boxes_mono hh (fun s t => (hfi s t).add (hci s t)) scaled_error_intervals 4 center (by
    intro v hv
    have huv : U ≤ v := by dsimp [U]; norm_num at hv ⊢; linarith [hv.1]
    have hm := signed_abel_lower_new hU huv
    change f v + -(T+R) ≤ scaledError v
    dsimp only [T,R,f,scaledError]
    linarith only [hm])
  rw [boxes_add hfi hci,boxes_const hh] at hbox
  have he : exp (-U) ≤ exp (-99) := exp_le_exp.mpr (by linarith only [hU])
  have hre : (1/(1/4:ℝ)+3)*(4*exp (-U))+R ≤ 1e-25 := by
    apply le_trans _ residual_bound
    dsimp only [R]
    calc _ = (4*(1/(1/4:ℝ)+3)+4/220+8.4)*exp (-U) := by ring
         _ ≤ (4*(1/(1/4:ℝ)+3)+4/220+8.4)*exp (-99) := mul_le_mul_of_nonneg_left he (by norm_num)
         _ ≤ 4*exp (-99)*(1/a+3+1/99+2.1) := by dsimp [a]; nlinarith only [exp_pos (-99)]
  change boxes (1/4:ℝ) f 4 center+(-(T+R)) ≤ _ at hbox
  change |boxes (1/4:ℝ) f 4 center| ≤ A+(1/(1/4:ℝ)+3)*(4*exp (-U)) at hmain
  calc -(2.61e-6+1e-25) ≤ -((A+T)+((1/(1/4:ℝ)+3)*(4*exp (-U))+R)) :=
         neg_le_neg (add_le_add hj hre)
       _ = -(A+(1/(1/4:ℝ)+3)*(4*exp (-U)))+(-(T+R)) := by ring
       _ ≤ boxes (1/4:ℝ) f 4 center+(-(T+R)) := add_le_add_left (abs_le.mp hmain).1 _
       _ ≤ _ := hbox

end MertensLogWindows
end


namespace MertensGoodWindows

open Real Finset MeasureTheory MertensBox GoldbachMertensSource ExplicitReciprocalTail

private theorem scaled_endpoint_loss {y : ℝ} (hy : 220 ≤ y) :
    y / exp y ≤ 1e-8 := by
  have hp : 0 < y := by linarith
  have hex : y^6/720 ≤ exp y := by
    convert Real.pow_div_factorial_le_exp y hp.le 6 using 1; norm_num [Nat.factorial]
  have h₅ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 220) hy 5
  apply (div_le_iff₀ (exp_pos _)).mpr
  nlinarith only [hex, mul_le_mul_of_nonneg_right h₅ hp.le, hp]

private theorem strictSum_mono {y v : ℝ} (hyv : y ≤ v) :
    strictSum (exp y) ≤ strictSum (exp v) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (range_mono (Nat.ceil_mono (exp_le_exp.mpr hyv)))
  · intro p _ _; positivity

theorem good_window_of_average {U : ℝ} (hU : 220 ≤ U)
    (havg : -(2.701e-6:ℝ) ≤ boxes (1/4) scaledError 4 (U+1)) :
    ∃ y ∈ Set.Icc U (U+2), ∀ v ∈ Set.Icc y (y+1e-7),
      log (log (exp v)) + (eulerMascheroniConstant +
        ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) -
        2964e-9 / log (exp v) ≤
        ∑ p ∈ (range ⌈exp v⌉₊).filter Nat.Prime, (1:ℝ)/p := by
  have hw : ∃ y ∈ Set.Icc U (U+2), -(2.72e-6:ℝ) ≤ scaledError y := by
    by_contra! bad
    have hc : OnIntervals (fun _ : ℝ => -(2.72e-6:ℝ)) := fun _ _ => intervalIntegrable_const
    have hm := boxes_mono (by norm_num : (0:ℝ)<1/4) scaled_error_intervals hc 4 (U+1)
      (fun t ht => (bad t ⟨by norm_num at ht; linarith [ht.1], by norm_num at ht; linarith [ht.2]⟩).le)
    rw [boxes_const (by norm_num : (0:ℝ)<1/4)] at hm
    linarith only [havg, hm]
  obtain ⟨y,hy,hgood⟩ := hw
  have hy220 := hU.trans hy.1
  have hyp : 0 < y := by linarith
  have hc := WeightedSecondAbel.mangoldt_error_le_prime_error (exp y)
  change E₂Λ (exp y) ≤ primeSum (exp y)-log (log (exp y))-M at hc
  rw [log_exp, ← ExplicitReciprocalTail.constant_eq] at hc
  have hc' := mul_le_mul_of_nonneg_left hc hyp.le
  change -(2.72e-6:ℝ) ≤ y*E₂Λ (exp y) at hgood
  have hprime := (strict_endpoints (exp y) (exp_pos _)).2
  have hloss := scaled_endpoint_loss hy220
  have he : y * (primeSum (exp y) - strictSum (exp y)) ≤ 1e-8 := by
    apply le_trans _ hloss
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith only [hprime, one_div (exp y)]) hyp.le
  have hs : log y + mertensConstant - 2.73e-6 / y ≤ strictSum (exp y) := by
    have hmul : (log y + mertensConstant - strictSum (exp y)) * y ≤ 2.73e-6 := by
      linarith only [hgood.trans hc', he]
    linarith only [(le_div_iff₀ hyp).mpr hmul]
  refine ⟨y,hy,?_⟩
  intro v hv
  have hvp := hyp.trans_le hv.1
  rw [log_exp]
  change log v + mertensConstant - 2964e-9 / v ≤ strictSum (exp v)
  have hl := Real.log_le_sub_one_of_pos (div_pos hvp hyp)
  rw [Real.log_div hvp.ne' hyp.ne'] at hl
  have hl' : log v - log y ≤ 1e-7 / y := by
    apply hl.trans
    rw [show v/y-1=(v-y)/y by field_simp]
    apply div_le_div_of_nonneg_right _ hyp.le
    linarith only [hv.2]
  have ha : 2.83e-6 / y ≤ 2964e-9 / v := by
    apply (div_le_div_iff₀ hyp hvp).2
    linarith only [hy220, hv.2]
  have hsum : 2.73e-6/y+1e-7/y=2.83e-6/y := by ring
  exact (show log v + mertensConstant - 2964e-9/v ≤ strictSum (exp y)
    by linarith only [hs, hl', ha, hsum]).trans (strictSum_mono hv.1)

end MertensGoodWindows

namespace MertensGoodWindows
open Real Finset

theorem good_window {U : ℝ} (hU : 220 ≤ U) :
    ∃ y ∈ Set.Icc U (U+2), ∀ v ∈ Set.Icc y (y+1e-7),
      log (log (exp v)) + (eulerMascheroniConstant +
        ∑' p : Nat.Primes, (log (1-1/((p:ℕ):ℝ))+1/((p:ℕ):ℝ))) -
        2964e-9 / log (exp v) ≤
        ∑ p ∈ (range ⌈exp v⌉₊).filter Nat.Prime, (1:ℝ)/p := by
  apply good_window_of_average hU
  have h := MertensLogWindows.averaged_error_new (center := U+1) (by linarith)
  exact (by norm_num : -(2.701e-6:ℝ) ≤ -(2.61e-6+1e-25)).trans h

end MertensGoodWindows

noncomputable section
namespace CurrentLowSpectrum
open Real Complex Finset MertensCountedBand MertensWeightedSecant

def height : ℝ := grid 211

theorem height_value : height = 92274688 := by
  norm_num [height,grid_eq,show Nat.mod 211 8 = 3 by decide]

private theorem half_bound {x b : ℝ} (hx : (10 : ℝ)^15 ≤ x) (hb : b ≤ 1/2) :
    x^(b-1) ≤ 3.163e-8 := by
  have h1 : 1 ≤ x := by linarith
  have hroot : 31622000 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  calc
    x^(b-1) ≤ x^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = (√x)⁻¹ := by rw [Real.rpow_neg (by linarith : 0 ≤ x), ← Real.sqrt_eq_rpow]
    _ ≤ 3.163e-8 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private def rounded (q : ℚ) : ℚ := (⌈q*10^23⌉ : ℤ)/(10^23 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)

private def cap (n : ℕ) : ℚ := if 211 ≤ n then countCapQ n else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem cap_sum : (∑ n ∈ Ico 16 800, rounded (cap n)) ≤ (66314 / 10^12 : ℚ) := by
  decide +kernel

private theorem cap_sum_real : (∑ n ∈ Ico 16 800, (cap n : ℝ)) ≤ 6.6314e-8 := by
  have h := (Finset.sum_le_sum (fun n (_ : n ∈ Ico 16 800) => le_rounded (cap n))).trans cap_sum
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  convert hr using 1; norm_num

-- The spectral mass above the fixed height has no finite-RH premise.
theorem high_ordinate_bound {x : ℝ} (hx : (10:ℝ)^15 ≤ x) (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, if height < |z.im| then ordinateMass z*x^(z.re-1) else 0) ≤ 3.316e-8 := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  let factor : ℝ := (1+3.163e-8)/2
  have hf : 0 ≤ factor := by norm_num [factor]
  apply le_trans (sum_bands Z grid _ (fun n => factor*(cap n:ℝ))
    (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega)) ?_)
  · rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left cap_sum_real hf).trans (by norm_num [factor])
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n :=
    Finset.mem_filter.mp hz
  change (∑ z ∈ F, _) ≤ _
  by_cases hn' : 211 ≤ n
  · have hhigh (z : ℂ) (hz : z ∈ F) : height < |z.im| := (grid_mono hn').trans_lt (mem hz).2.1
    simp only [sum_congr rfl (fun z hz => ite_eq_left (hhigh z hz)),cap,ite_eq_left hn']
    have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
    have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
      obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
      exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
    have hc' : ∑ z ∈ F, ordinateMass z ≤ countCap n := by
      rw [countCap_eq]
      exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
    have hpair := paired_band_bound Z hZ (grid n) (upper n) x 1 3.163e-8
      (fun z hz => Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith only [(crit (mem hz).1).2.1]))
      (fun _ _ hb => half_bound hx hb)
    exact hpair.trans (mul_le_mul_of_nonneg_left hc' hf)
  · have hl : upper n ≤ height := by rw [←grid_next]; exact grid_mono (by omega)
    have hsmall (z : ℂ) (hz : z∈F) : ¬ height < |z.im| := not_lt.mpr ((mem hz).2.2.trans hl)
    simp only [sum_congr rfl (fun z hz => ite_eq_right (hsmall z hz)), sum_const_zero, cap, ite_eq_right hn', Rat.cast_zero, mul_zero, le_refl]

theorem plain_mass (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re<1 ∧ riemannZeta z=0) :
    (∑ z ∈ F, ordinateMass z) ≤ 2 / 39 := by
  classical
  let X := F.subtype (fun z => riemannXi z = 0)
  have hXi {z : ℂ} (hz : z ∈ F) : riemannXi z = 0 :=
    (XiZetaOrder.zero_iff riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      z ⟨(hf z hz).1,(hf z hz).2.1⟩).mp (hf z hz).2.2
  have hs : (∑ z ∈ X, (analyticOrderNatAt riemannXi z.val:ℝ)/z.val.im^2) =
      ∑ z ∈ F, (analyticOrderNatAt riemannXi z:ℝ)/z.im^2 := by
    apply Finset.sum_subtype_of_mem (fun z : ℂ => (analyticOrderNatAt riemannXi z:ℝ)/z.im^2)
    exact fun _ hz => hXi hz
  have he : (∑ z ∈ F, ordinateMass z) = ∑ z ∈ F, (analyticOrderNatAt riemannXi z:ℝ)/z.im^2 := by
    apply sum_congr rfl
    intro z hz
    rw [ordinateMass,sq_abs,XiZetaOrder.order_eq riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) differentiable_riemannXi z
      ⟨(hf z hz).1,(hf z hz).2.1⟩]
  rw [he,←hs]
  apply (MertensLowZero.ordinate_square_budget _).le

def LowRectangle : Prop := ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 →
  |z.im| ≤ height → z.re ≤ 1/2

theorem finite_spectrum {x : ℝ} (hx : (10:ℝ)^15 ≤ x) (box : LowRectangle)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, ordinateMass z*x^(z.re-1)) ≤ 3.479e-8 := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  let small := Z.filter (fun z => |z.im| ≤ height)
  have hsmall : (∑ z ∈ small, ordinateMass z*x^(z.re-1)) ≤ 3.163e-8*(2/39) := by
    calc _ ≤ ∑ z ∈ small, ordinateMass z * 3.163e-8 := by
               apply sum_le_sum
               intro z hz
               obtain ⟨hzZ, hh⟩ := Finset.mem_filter.mp hz
               obtain ⟨ha,hb,hζ⟩ := crit hzZ
               exact mul_le_mul_of_nonneg_left (half_bound hx (box z ha hb hζ hh))
                 (by unfold ordinateMass; positivity)
         _ = 3.163e-8 * (∑ z ∈ small, ordinateMass z) := by rw [←Finset.sum_mul,mul_comm]
         _ ≤ _ := mul_le_mul_of_nonneg_left (plain_mass small (fun z hz => crit (Finset.mem_filter.mp hz).1)) (by norm_num)
  have hhi := high_ordinate_bound hx Z hZ
  have hid : (∑ z ∈ Z, ordinateMass z*x^(z.re-1)) =
      (∑ z ∈ small, ordinateMass z*x^(z.re-1)) +
      (∑ z ∈ Z, if height < |z.im| then ordinateMass z*x^(z.re-1) else 0) := by
    simp only [small, sum_filter, ←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases hz : height < |z.im|
    · simp only [ite_eq_right (not_le.mpr hz), ite_eq_left hz, zero_add]
    · simp only [ite_eq_left (le_of_not_gt hz), ite_eq_right hz, add_zero]
  rw [hid]
  linarith only [hsmall,hhi]

-- The truncated explicit formula and its rearrangement follow the verified
-- community module Task636e1b9182c92dbd48d71a41.
private theorem cutoff_error {x : ℝ} (hx : (10:ℝ)^15 ≤ x) :
    2*(Real.log cutHeight+5)/cutHeight+4/x ≤ (4.001e-15:ℝ) := by
  have h4 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ)<10^15) hx
  unfold cutHeight
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat] at *
  linarith only [Real.log_two_lt_d9,h4]

private theorem integrated_of_mass {x B : ℝ} (hxbase : (10:ℝ)^15 ≤ x)
    (hγ : ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → 0 < |z.im|)
    (hmass : ∀ Z : Finset ℂ, ZeroSet Z →
      (∑ z ∈ Z, ((analyticOrderNatAt riemannZeta z:ℝ)/|z.im|^2)*x^(z.re-1))
        ≤ B) :
    |MertensHighPsi.integratedPsi x-x^2/2| ≤ x^2*(B+4.001e-15) := by
  classical
  have hx : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x cutHeight hx2
    (by norm_num [cutHeight])
  let zeroTerm := fun y : ℝ => fun z : ℂ => (analyticOrderNatAt riemannZeta z:ℂ)*(y:ℂ)^(z+1)/(z*(z+1))
  let S := ∑ z ∈ Z, zeroTerm x z
  have hs : ‖S‖ ≤ x^2*(B) := by
    dsimp only [S]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hmass Z hZ) (sq_nonneg x))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨hz0,hz1,_,hz3⟩ := (hZ z).mp hz
    have him := hγ z hz0 hz1 hz3
    have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
      rw [sq]; exact mul_le_mul (Complex.abs_im_le_norm z)
        (by simpa using Complex.abs_im_le_norm (z+1)) him.le (norm_nonneg z)
    have hid : x^(z.re+1) = x^(z.re-1)*x^2 := by
      rw [sq,←mul_assoc,←Real.rpow_add_one hx.ne',sub_add_cancel,←Real.rpow_add_one hx.ne']
    dsimp only [zeroTerm]
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.add_re,Complex.one_re,hid]
    apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden).trans_eq
    ring
  change ‖(MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S)‖ ≤ _ at he
  have hreal : |MertensHighPsi.integratedPsi x-x^2/2| ≤
      (2*x^2*(Real.log cutHeight+5)/cutHeight+4*x) + x^2*(B) := by
    calc _ = ‖(MertensHighPsi.integratedPsi x:ℂ)-((x^2/2:ℝ):ℂ)‖ := by
           rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
         _ = ‖((MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-S))-S‖ := by congr 1; abel
         _ ≤ _ := (norm_sub_le _ _).trans (add_le_add he hs)
  have hr := mul_le_mul_of_nonneg_right (cutoff_error hxbase) (sq_nonneg x)
  have hi : (4/x)*x^2 = 4*x := by field_simp
  nlinarith only [hreal,hr,hi]

-- Only the finite low rectangle remains as input to this integrated estimate.
theorem integrated_from_finite_prefix {x : ℝ} (hx : (10:ℝ)^15 ≤ x) (box : LowRectangle) :
    |MertensHighPsi.integratedPsi x - x^2/2| ≤ (3.48e-8:ℝ)*x^2 := by
  have h := integrated_of_mass hx (B:=3.479e-8)
    (fun z ha hb hz => lt_trans (by norm_num) (zero_height_four z ⟨ha,hb,hz⟩))
    (fun Z hZ => finite_spectrum hx box Z hZ)
  rw [mul_comm (3.48e-8:ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg x))

noncomputable def integratedTerm (x : ℝ) (z : ℂ) : ℂ :=
  (analyticOrderNatAt riemannZeta z : ℂ)*(x:ℂ)^(z+1)/(z*(z+1))

private theorem norm_term_le {x : ℝ} (hx : 0<x) {z : ℂ}
    (hz : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0) :
    ‖integratedTerm x z‖ ≤ x^2*(ordinateMass z*x^(z.re-1)) := by
  have him : 0 < |z.im| := lt_trans (by norm_num) (zero_height_four z hz)
  have hden : |z.im|^2 ≤ ‖z‖*‖z+1‖ := by
    rw [sq]; exact mul_le_mul (Complex.abs_im_le_norm z)
      (by simpa using Complex.abs_im_le_norm (z+1)) him.le (norm_nonneg z)
  have hid : x^(z.re+1) = x^(z.re-1)*x^2 := by
    rw [sq,←mul_assoc,←Real.rpow_add_one hx.ne',sub_add_cancel,←Real.rpow_add_one hx.ne']
  unfold integratedTerm ordinateMass
  rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re,Complex.one_re,hid]
  apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos him) hden).trans_eq
  ring

-- The signed sum over low ordinates is estimated unconditionally.
theorem integrated_explicit_low_prefix {x : ℝ} (hx : (10:ℝ)^15 ≤ x) :
    ∃ F : Finset ℂ,
      (∀ z : ℂ, z ∈ F ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ height ∧ riemannZeta z = 0) ∧
      ‖(MertensHighPsi.integratedPsi x : ℂ) - ((x^2/2 : ℝ) : ℂ) +
          ∑ z ∈ F, integratedTerm x z‖ ≤ 3.3161e-8*x^2 := by
  classical
  obtain ⟨Z,hZ,he⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi x cutHeight
    (by linarith) (by norm_num [cutHeight])
  let F := Z.filter (fun z => |z.im| ≤ height)
  refine ⟨F,?_,?_⟩
  · intro z
    simp only [F,mem_filter,hZ]
    refine ⟨fun ⟨⟨ha,hb,_,hz⟩,hh⟩ => ⟨ha,hb,hh,hz⟩, ?_⟩
    rintro ⟨ha,hb,hh,hz⟩
    exact ⟨⟨ha,hb,hh.trans (by norm_num [height_value,cutHeight]),hz⟩,hh⟩
  let high := fun z : ℂ => if height < |z.im| then integratedTerm x z else 0
  have hs : (∑ z ∈ Z, integratedTerm x z) =
      (∑ z ∈ F, integratedTerm x z) + ∑ z ∈ Z, high z := by
    simp only [F,sum_filter,←sum_add_distrib,high]
    apply sum_congr rfl
    intro z _
    by_cases h : height < |z.im|
    · simp only [ite_eq_right (not_le.mpr h), ite_eq_left h, zero_add]
    · simp only [ite_eq_left (le_of_not_gt h), ite_eq_right h, add_zero]
  have hhi : ‖∑ z ∈ Z, high z‖ ≤ x^2*3.316e-8 := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (high_ordinate_bound hx Z hZ) (sq_nonneg x))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro z hz
    unfold high
    split
    · obtain ⟨ha,hb,_,hζ⟩ := (hZ z).mp hz
      exact norm_term_le (by linarith) ⟨ha,hb,hζ⟩
    · simp
  change ‖(MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-∑ z ∈ Z, integratedTerm x z)‖ ≤ _ at he
  have hsmall := mul_le_mul_of_nonneg_right (cutoff_error hx) (sq_nonneg x)
  have hrem : 2*x^2*(Real.log cutHeight+5)/cutHeight+4*x ≤ 4.001e-15*x^2 := by
    have hi : 4/x*x^2 = 4*x := by field_simp
    nlinarith only [hsmall,hi]
  calc
    _ = ‖((MertensHighPsi.integratedPsi x:ℂ)-(((x^2/2:ℝ):ℂ)-∑ z ∈ Z,integratedTerm x z))-
      ∑ z ∈ Z,high z‖ := by rw [hs]; congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (he.trans hrem) hhi).trans
      (by nlinarith only [sq_nonneg x]))

end CurrentLowSpectrum
end


noncomputable section
namespace CurrentLowBoxes
open Real Finset Filter MeasureTheory MertensBox ExplicitReciprocalTail GoldbachMertensSource

private theorem tangent {L y : ℝ} (hL : 0<L) (hy : 0<y) :
    y*log L + (y-L) ≤ y*log y := by
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hL hy)) hy.le
  rw [log_div hL.ne' hy.ne'] at h
  have he : (L/y-1)*y = L-y := by field_simp
  rw [he] at h
  linarith only [h]

private theorem endpoint_price {L : ℝ} (hL : 34 ≤ L) : L/exp L ≤ 1e-12 := by
  have hbase := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
    (by linarith only [exp_one_gt_d9] : 2.7 ≤ exp 1) 34
  rw [←exp_nat_mul] at hbase
  norm_num only [Nat.cast_ofNat,mul_one] at hbase
  have hsmall : 34 ≤ 1e-12*exp 34 := by linarith only [hbase]
  have hs := add_one_le_exp (L-34)
  have hh := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 34)
  have he := mul_le_mul_of_nonneg_right hsmall (exp_pos (L-34)).le
  rw [mul_assoc,←exp_add,show 34+(L-34)=L by ring] at he
  exact (div_le_iff₀ (exp_pos L)).mpr (by linarith only [hh,hL, he])

-- Six averaging boxes are shifted so their support stays on the left of L.
-- Only a possible prime exactly at exp L contributes to the price.
theorem strict_from_left_average {L : ℝ} (hL : 34 ≤ L)
    (average : -(1.763e-6:ℝ) ≤ boxes (2e-7:ℝ) scaledError 6 (L-1.2e-6)) :
    log L + mertensConstant - 2964e-9/L ≤ strictSum (exp L) := by
  let C := strictSum (exp L) - mertensConstant - log L
  have hLp : 0 < L := by linarith
  let d : ℝ := 1.2e-6
  let h : ℝ := 2e-7
  let ε : ℝ := 1e-12
  have hh : 0<h := by norm_num [h]
  have hg : Continuous (fun y : ℝ => (C-1)*y+(L+ε)) := by fun_prop
  have hmono := boxes_mono hh scaled_error_intervals (fun a b => hg.intervalIntegrable a b) 6 (L-d) (by
    intro y hy
    have hy0 : 0 < y := by dsimp only [d,h] at hy; linarith only [hy.1,hL]
    have hyL : y ≤ L := by dsimp only [d,h] at hy; linarith only [hy.2]
    have hp : y*(primeSum (exp y)-strictSum (exp L)) ≤ ε := by
      rcases lt_or_eq_of_le hyL with hlt | heq
      · exact (mul_nonpos_of_nonneg_of_nonpos hy0.le (sub_nonpos.mpr
          (SmoothedMertensTransfer.inclusive_le_strict (exp_pos y).le (exp_lt_exp.mpr hlt)))).trans
          (by norm_num [ε])
      · subst y
        have he := (strict_endpoints (exp L) (exp_pos L)).2
        have hdiff : primeSum (exp L)-strictSum (exp L) ≤ 1/exp L := by linarith only [he]
        calc _ ≤ L*(1/exp L) := mul_le_mul_of_nonneg_left hdiff hLp.le
             _ = L/exp L := by ring
             _ ≤ ε := endpoint_price hL
    have hc := WeightedSecondAbel.mangoldt_error_le_prime_error (exp y)
    change E₂Λ (exp y) ≤ primeSum (exp y)-log (log (exp y))-M at hc
    rw [log_exp,←ExplicitReciprocalTail.constant_eq] at hc
    have h4 := mul_le_mul_of_nonneg_left hc hy0.le
    change y*E₂Λ (exp y) ≤ _
    dsimp only [C]
    nlinarith only [h4,hp,tangent hLp hy0])
  have hlin : boxes h (fun y : ℝ => (C-1)*y+(L+ε)) 6 (L-d) = (C-1)*(L-d)+(L+ε) := by
    have hi : OnIntervals (fun y : ℝ => (C-1)*y) := fun a b =>
      (continuous_const.mul continuous_id).intervalIntegrable a b
    rw [boxes_add hi (fun _ _ => intervalIntegrable_const),boxes_scale,boxes_const hh]
    change (C-1)*boxes h id 6 (L-d)+_ = _
    rw [boxes_id hh]
  rw [hlin] at hmono
  have hscaled : -(1.763e-6+d+ε) ≤ (L-d)*C := by
    change -(1.763e-6:ℝ) ≤ boxes h scaledError 6 (L-d) at average
    linarith only [average.trans hmono]
  have hld : 0 < L-d := by dsimp [d]; linarith only [hL]
  have hb : -(2964e-9:ℝ) ≤ C*L := by
    apply le_of_mul_le_mul_right (a:=L-d) _ hld
    have hs := mul_le_mul_of_nonneg_left hscaled hLp.le
    dsimp only [d,ε] at hs ⊢
    nlinarith only [hs,hL]
  have hres := (div_le_iff₀ hLp).mpr hb
  dsimp only [C] at hres
  rw [neg_div] at hres
  linarith only [hres]

end CurrentLowBoxes
end


-- The support and Fourier estimates extend the two-box argument of Task636e1b9182c92dbd48d71a41 (Apache-2.0).
namespace CurrentBoxSix
open Real MertensBox
noncomputable section
abbrev halfWidth : ℝ := 2e-7

private theorem cosh_width : Real.cosh halfWidth ≤ 1.000002 := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x:=halfWidth) (by norm_num [halfWidth]))).2
  have hm := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -halfWidth)
    (by norm_num [halfWidth]))).2
  rw [Real.cosh_eq]
  dsimp [halfWidth] at he hm ⊢
  linarith only [he,hm]


private theorem multiplier_bound (z : CriticalZero) :
    ‖MertensBox.multiplier halfWidth (z.val-1)‖ ≤ 1.000002/(halfWidth*|z.val.im|) := by
  let w := (z.val-1)*(halfWidth:ℂ)
  have hp : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hr : |w.re| ≤ |halfWidth| := by
    simp only [w,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,Complex.one_re,abs_mul]
    have hh : |z.val.re-1| ≤ 1 := abs_le.mpr ⟨by linarith only [z.property.1],by linarith only [z.property.2.1]⟩
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (one_mul _)
  have hn : ‖Complex.sinh w‖ ≤ 1.000002 := by
    calc _ = ‖Complex.exp w-Complex.exp (-w)‖/2 := by rw [Complex.sinh,norm_div]; norm_num
         _ ≤ (‖Complex.exp w‖+‖Complex.exp (-w)‖)/2 := by gcongr; exact norm_sub_le ..
         _ = Real.cosh w.re := by rw [Real.cosh_eq,Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
         _ ≤ _ := (Real.cosh_le_cosh.mpr hr).trans cosh_width
  have hd : halfWidth*|z.val.im| ≤ ‖w‖ := by
    change _ ≤ ‖(z.val-1)*(halfWidth:ℂ)‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : 0<halfWidth), mul_comm ‖z.val-1‖ halfWidth]
    exact mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm (z.val-1)) (by norm_num)
  change ‖Complex.sinh w / w‖ ≤ _
  rw [norm_div]
  exact div_le_div₀ (by norm_num) hn (mul_pos (by norm_num : 0<halfWidth) hp) hd

theorem mode_le (center : ℝ) (z : CriticalZero) :
    ‖averagedMode halfWidth 6 center z‖ ≤
      mass z * exp ((center-6*halfWidth)*(z.val.re-1)) * (|z.val.im|+1) *
      (min 1.000002 (1.000002/(halfWidth*|z.val.im|)))^6 := by
  let w := z.val-1
  let U := center-6*halfWidth
  let E := Real.exp (U*(z.val.re-1))
  let osc := MertensBox.multiplier halfWidth w ^ 6 * Complex.exp (w*(center:ℂ))
  have hw : w ≠ 0 := by
    intro h; have hh := z.property.2.1; rw [show z.val = 1 from sub_eq_zero.mp h] at hh; simp at hh
  have he (v : ℝ) (hv : U ≤ v) : ‖Complex.exp (w*(v:ℂ))‖ ≤ E := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply Real.exp_le_exp.mpr
    change (z.val.re-1)*v ≤ U*(z.val.re-1)
    rw [mul_comm (z.val.re-1)]
    exact mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr z.property.2.1.le)
  have hsup : ‖osc‖ ≤ E := by
    change ‖(Complex.sinh (w*(halfWidth:ℂ))/(w*(halfWidth:ℂ)))^6*Complex.exp (w*(center:ℂ))‖ ≤ E
    rw [←boxes_exp (by norm_num : 0<halfWidth) hw 6 center]
    apply boxes_bound (by norm_num : 0<halfWidth)
    intro v hv
    apply he
    simpa only [U,Nat.cast_ofNat] using hv.1

  let G := |z.val.im|
  have hE : 0 ≤ E := (exp_pos _).le
  have hγpos : 0<G := by dsimp [G]; linarith only [ordinate_gt_six z]
  have hhpos : 0<halfWidth := by norm_num [halfWidth]
  have hboth : ‖osc‖ ≤ E*(min 1.000002 (1.000002/(halfWidth*G)))^6 := by
    rcases le_total (1.000002:ℝ) (1.000002/(halfWidth*G)) with h1|h2
    · rw [min_eq_left h1]
      exact hsup.trans (le_mul_of_one_le_right hE (by norm_num))
    · rw [min_eq_right h2,mul_comm E]
      simp only [osc,norm_mul,norm_pow]
      have hm := pow_le_pow_left₀ (norm_nonneg _) (multiplier_bound z) 6
      exact mul_le_mul hm (he center (by dsimp [U]; norm_num [halfWidth]))
        (norm_nonneg _) (pow_nonneg (div_nonneg (by norm_num) (mul_nonneg hhpos.le hγpos.le)) _)
  have hγ : 0 < |z.val.im| := by linarith only [ordinate_gt_six z]
  have hcoeff : ‖(z.val+2)*amp z‖ ≤ mass z*(|z.val.im|+1) := by
    apply (coeff_bound z).trans_eq
    unfold mass
    field_simp [hγ.ne']
  calc ‖averagedMode halfWidth 6 center z‖ = ‖(z.val+2)*amp z‖ * ‖osc‖ := by
          unfold averagedMode; dsimp only [osc,w]; rw [mul_assoc _ (MertensBox.multiplier _ _ ^ 6), norm_mul]
       _ ≤ (mass z*(|z.val.im|+1))*(E*min 1.000002 (1.000002/(halfWidth*G))^6) :=
          mul_le_mul hcoeff hboth (norm_nonneg _) (mul_nonneg (mass_nonneg _) (by positivity))
       _ = _ := by dsimp only [E,U,G]; ring

end
end CurrentBoxSix

noncomputable section
namespace CurrentLowSix
open Finset Real MertensCountedBand MertensWeightedSecant CurrentLowSpectrum

def shape (t : ℝ) : ℝ := (t+1)*(min 1.000002 (1.000002/(2e-7*t)))^6

theorem shape_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ shape t := by unfold shape; positivity

def upperShapeQ (n : ℕ) : ℚ :=
  (upperQ n+1)*(min (1000002/1000000) ((1000002/1000000)/(2/10^7*gridQ n)))^6

def massQ (n : ℕ) : ℚ :=
  if 48 ≤ n then countCapQ n * (if n < 211 then 324/10^10 else 1) * upperShapeQ n else 0

private def rounded (q : ℚ) : ℚ := (⌈q*10^23⌉ : ℤ)/(10^23 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem rounded_mass : (∑ n ∈ Ico 16 800, rounded (massQ n)) ≤ (13 / 10^7 : ℚ) := by
  decide +kernel
private theorem total_mass : (∑ n ∈ Ico 16 800, (massQ n : ℝ)) ≤ 1.3e-6 := by
  have h := (Finset.sum_le_sum (fun n (_ : n∈Ico 16 800) => le_rounded (massQ n))).trans rounded_mass
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  convert hr using 1; norm_num

theorem half_decay {u b : ℝ} (hu : 34.5 ≤ u) (hb : b ≤ 1/2) :
    exp (u*(b-1)) ≤ 3.24e-8 := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
    (by linarith only [exp_one_gt_d9] : 2.71828 ≤ exp 1) 17
  rw [←exp_nat_mul] at h₁
  norm_num only [Nat.cast_ofNat,mul_one] at h₁
  have h₂ := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1/4) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h₂
  have h₃ := mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le
  rw [← exp_add] at h₃
  calc _ ≤ exp (-(17+1/4:ℝ)) := by
             apply exp_le_exp.mpr
             nlinarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0≤u),hu]
       _ ≤ _ := by rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith only [h₃]

private theorem shape_bound {n : ℕ} {t : ℝ} (h : 0 < grid n) (hl : grid n ≤ t) (hh : t ≤ upper n) :
    shape t ≤ (upperShapeQ n : ℝ) := by
  have hc : (upperShapeQ n : ℝ) =
      (upper n+1)*(min (1.000002:ℝ) (1.000002/(2e-7*grid n)))^6 := by
    simp [upperShapeQ,grid,upper]; norm_num
  rw [hc]
  unfold shape
  have ht : 0 < t := h.trans_le hl
  apply mul_le_mul (by linarith only [hh]) _ (by positivity) (by linarith only [hh,hl,h])
  apply pow_le_pow_left₀ (by positivity)
  apply min_le_min_left
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith only [hl]

private theorem grid_mid : grid 48 = 64 := by norm_num [grid_eq,show Nat.mod 48 8 = 0 by decide]

theorem middle_high {u : ℝ} (hu : 34.5 ≤ u) (box : LowRectangle)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, if 64 < |z.im| then ordinateMass z * exp (u*(z.re-1))*shape |z.im| else 0) ≤ 1.3e-6 := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  apply le_trans (sum_bands Z grid _ (fun n => (massQ n : ℝ))
    (fun z hz => by rw [grid_start]; exact zero_height_four z (crit hz))
    (fun z hz => by rw [grid_end]; exact ((hZ z).mp hz).2.2.1)
    (fun n hn => grid_mono (by omega)) ?_) total_mass
  intro n hn
  rw [grid_next]
  let F := band Z (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈F) : z∈Z ∧ grid n < |z.im| ∧ |z.im| ≤ upper n := Finset.mem_filter.mp hz
  change (∑ z ∈ F, _) ≤ _
  by_cases hn' : 48 ≤ n
  · have hhigh (z : ℂ) (hz : z ∈ F) : 64 < |z.im| := by rw [←grid_mid]; exact (grid_mono hn').trans_lt (mem hz).2.1
    simp only [sum_congr rfl (fun z hz => ite_eq_left (hhigh z hz)),massQ,ite_eq_left hn',Rat.cast_mul]
    let B : ℚ := if n < 211 then 324/10^10 else 1
    have hB : 0 ≤ (B:ℝ) := by unfold B; split <;> norm_num
    have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
    have hc := ordinate_mass_le hg (grid_le_upper n) F (fun z hz => by
      obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
      exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
    have hc' : ∑ z ∈ F, ordinateMass z ≤ countCap n := by
      rw [countCap_eq]
      exact hc.trans (rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n))
    have hfac {z : ℂ} (hz : z ∈ F) : exp (u*(z.re-1)) ≤ (B:ℝ) := by
      obtain ⟨ha,hb,hζ⟩ := crit (mem hz).1
      unfold B
      split
      · rename_i h
        have hh : |z.im| ≤ height := (mem hz).2.2.trans (by rw [←grid_next]; exact grid_mono (by omega))
        apply (half_decay hu (box z ha hb hζ hh)).trans
        norm_num
      · simp only [Rat.cast_one,Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hS : 0 ≤ (upperShapeQ n : ℝ) := (shape_nonneg (t:=grid n) (by linarith)).trans
      (shape_bound (by linarith) le_rfl (grid_le_upper n))
    calc _ ≤ ∑ z ∈ F, ordinateMass z*((B:ℝ)*(upperShapeQ n:ℝ)) := by
             apply sum_le_sum
             intro z hz
             rw [mul_assoc]
             apply mul_le_mul_of_nonneg_left _ (by unfold ordinateMass; positivity)
             exact mul_le_mul (hfac hz) (shape_bound (by linarith) (mem hz).2.1.le (mem hz).2.2)
               (shape_nonneg (abs_nonneg z.im)) hB
         _ = (∑ z ∈ F, ordinateMass z)*((B:ℝ)*(upperShapeQ n:ℝ)) := (sum_mul ..).symm
         _ ≤ _ := by
             change _ ≤ ((countCap n)*(B:ℝ))*(upperShapeQ n:ℝ)
             rw [mul_assoc]
             exact mul_le_mul_of_nonneg_right hc' (mul_nonneg hB hS)
  · have hl : upper n ≤ 64 := by rw [←grid_mid,←grid_next]; exact grid_mono (by omega)
    have hsmall (z : ℂ) (hz : z∈F) : ¬ 64 < |z.im| := not_lt.mpr ((mem hz).2.2.trans hl)
    simp only [sum_congr rfl (fun z hz => ite_eq_right (hsmall z hz)), sum_const_zero, massQ,
      ite_eq_right hn', Rat.cast_zero, le_refl]

theorem large_height_shape {t : ℝ} (ht : cutHeight ≤ t) : shape t ≤ 1 := by
  have hT : (10:ℝ)^14 ≤ cutHeight := by norm_num [cutHeight]
  have hp : 0 < t := by linarith
  let C : ℝ := min 1.000002 (1.000002/(2e-7*t))
  have h0 : 0 ≤ C := by dsimp [C]; positivity
  have hcap : C ≤ 6000000/t := by
    apply (min_le_right ..).trans
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    linarith only [hp]
  have h1 : C ≤ 1 := hcap.trans ((div_le_one hp).mpr (by linarith))
  change (t+1)*C^6 ≤ 1
  have hpow : C^6 ≤ (6000000/t)^2 :=
    (pow_le_pow_of_le_one h0 h1 (by decide : 2 ≤ 6)).trans (pow_le_pow_left₀ h0 hcap 2)
  calc _ ≤ (2*t)*(6000000/t)^2 := mul_le_mul (by linarith) hpow (by positivity) (by positivity)
       _ = 72000000000000/t := by field_simp; ring
       _ ≤ 1 := (div_le_one hp).mpr (by linarith)

theorem bounded_set {u : ℝ} (hu : 34.5 ≤ u) (box : LowRectangle)
    (Z : Finset ℂ) (hZ : ZeroSet Z) :
    (∑ z ∈ Z, ordinateMass z*exp (u*(z.re-1))*shape |z.im|) ≤ 1.42e-6 := by
  classical
  have crit {z : ℂ} (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
    obtain ⟨h₁,h₂,_,h₃⟩ := (hZ z).mp hz
    exact ⟨h₁,h₂,h₃⟩
  let f := fun z : ℂ => ordinateMass z*exp (u*(z.re-1))*shape |z.im|
  let F := Z.filter (fun z => |z.im|≤64)
  have hsmall : (∑ z ∈ F, f z) ≤ (2/39)*3.24e-8*66 := by
    calc _ ≤ ∑ z ∈ F, ordinateMass z*(3.24e-8*66) := by
               apply sum_le_sum
               intro z hz
               obtain ⟨hzZ, hh⟩ := Finset.mem_filter.mp hz
               obtain ⟨ha,hb,hζ⟩ := crit hzZ
               have hβ := box z ha hb hζ (hh.trans (by norm_num [height_value]))
               have hs : shape |z.im| ≤ 66 := by
                 unfold shape
                 calc _ ≤ (64+1)*(1.000002:ℝ)^6 :=
                           mul_le_mul (by linarith only [hh])
                             (pow_le_pow_left₀ (by positivity) (min_le_left ..) 6) (by positivity) (by norm_num)
                      _ ≤ _ := by norm_num
               dsimp only [f]
               rw [mul_assoc]
               exact mul_le_mul_of_nonneg_left (mul_le_mul (half_decay hu hβ) hs
                   (shape_nonneg (abs_nonneg z.im)) (by norm_num))
                 (by unfold ordinateMass; positivity)
         _ = (∑ z ∈ F, ordinateMass z)*(3.24e-8*66) := (sum_mul ..).symm
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right
                       (plain_mass F (fun z hz => crit (mem_filter.mp hz).1)) (by norm_num)
  have hhi := middle_high hu box Z hZ
  have hid : (∑ z ∈ Z,f z) = (∑ z ∈ F,f z) + (∑ z ∈ Z,if 64 < |z.im| then f z else 0) := by
    simp only [F,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h : 64 < |z.im|
    · simp only [ite_eq_right (not_le.mpr h), ite_eq_left h, zero_add]
    · simp only [ite_eq_left (le_of_not_gt h), ite_eq_right h, add_zero]
  change (∑ z ∈ Z,f z) ≤ _
  rw [hid]
  change (∑ z ∈ Z, if 64 < |z.im| then f z else 0) ≤ _ at hhi
  linarith only [hsmall,hhi]

set_option maxRecDepth 6000 in
theorem finite_sum {u : ℝ} (hu : 34.5 ≤ u) (box : LowRectangle) (F : Finset ℂ)
    (hF : ∀ z ∈ F, 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0) :
    (∑ z ∈ F, ordinateMass z*exp (u*(z.re-1))*shape |z.im|) ≤ 1.421e-6 := by
  classical
  have hT : 3 ≤ cutHeight := by norm_num [cutHeight]
  obtain ⟨Z,hZ,_⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 cutHeight (by norm_num) hT
  let f := fun z : ℂ => ordinateMass z*exp (u*(z.re-1))*shape |z.im|
  let G := F.filter (fun z => |z.im|≤cutHeight)
  let H := F.filter (fun z => ¬ |z.im|≤cutHeight)
  have incl : G ⊆ Z := by
    intro z hz
    obtain ⟨hm,hht⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,hζ⟩ := hF z hm
    exact (hZ z).mpr ⟨ha,hb,hht,hζ⟩
  have low : (∑ z ∈ G,f z) ≤ 1.42e-6 :=
    (sum_le_sum_of_subset_of_nonneg incl (fun z _ _ =>
      mul_nonneg (mul_nonneg (by unfold ordinateMass; positivity) (exp_pos _).le) (shape_nonneg (abs_nonneg z.im)))).trans
      (bounded_set hu box Z hZ)
  have high_mem {z : ℂ} (hz : z ∈ H) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 ∧ cutHeight < |z.im| := by
    obtain ⟨hm,hh⟩ := mem_filter.mp hz
    have h := hF z hm
    exact ⟨h.1,h.2.1,h.2.2,lt_of_not_ge hh⟩
  have hm := MertensDyadic.tail_mass cutHeight hT H (fun _ hz => high_mem hz)
  have logT : log cutHeight ≤ 70 := by
    rw [show cutHeight=(2:ℝ)^100 by rfl,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hconst : 2*(log cutHeight+5)/cutHeight ≤ 1e-10 := by
    apply (div_le_iff₀ (by norm_num [cutHeight] : 0<cutHeight)).mpr
    calc _ ≤ (150:ℝ) := by linarith only [logT]
         _ ≤ _ := by norm_num [cutHeight]
  have high : (∑ z ∈ H,f z) ≤ 1e-10 := by
    apply le_trans _ (hm.trans hconst)
    apply sum_le_sum
    intro z hz
    have hc := high_mem hz
    have hE : exp (u*(z.re-1)) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith only [hc.2.1]))
    change ordinateMass z*exp (u*(z.re-1))*shape |z.im| ≤ ordinateMass z
    rw [mul_assoc]
    apply mul_le_of_le_one_right (by unfold ordinateMass; positivity)
    simpa only [mul_one] using mul_le_mul hE (large_height_shape hc.2.2.2.le)
      (shape_nonneg (abs_nonneg z.im)) (by norm_num : (0:ℝ)≤1)
  have hs := Finset.sum_filter_add_sum_filter_not F (fun z : ℂ => |z.im|≤cutHeight) f
  change (∑ z ∈ F,f z) ≤ _
  change (∑ z ∈ G,f z)+(∑ z ∈ H,f z) = _ at hs
  rw [←hs]
  linarith only [low,high]

open MertensBox
theorem principal_bound {center : ℝ} (hu : 34.5 ≤ center-6*CurrentBoxSix.halfWidth) (box : LowRectangle) :
    |boxes CurrentBoxSix.halfWidth (fun v => logRate v+3*logQ v) 6 center| ≤ 1.46e-6 := by
  classical
  let U := center-6*CurrentBoxSix.halfWidth
  have hb (F : Finset UnconditionalZeroTail.CriticalZero) :
      |∑ z ∈ F,(averagedMode CurrentBoxSix.halfWidth 6 center z).re| ≤ 1.421e-6 := by
    let Z := F.image (fun z : UnconditionalZeroTail.CriticalZero => z.val)
    have hc (z : ℂ) (hz : z ∈ Z) : 0 < z.re ∧ z.re < 1 ∧ riemannZeta z=0 := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz
      exact w.property
    have hs := finite_sum hu box Z hc
    dsimp only [Z] at hs
    rw [sum_image (g:=fun z : UnconditionalZeroTail.CriticalZero => z.val)
      (fun _ _ _ _ he => Subtype.ext he)] at hs
    apply (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans hs)
    intro z _
    apply (Complex.abs_re_le_norm _).trans
    simpa only [shape,MertensBox.mass,CurrentBoxSix.halfWidth,mul_assoc] using CurrentBoxSix.mode_le center z
  have hh : 0 < CurrentBoxSix.halfWidth := by norm_num [CurrentBoxSix.halfWidth]
  have hlog : log 2 ≤ center-((5:ℝ)+1)*CurrentBoxSix.halfWidth := by
    rw [show (5:ℝ)+1=6 by norm_num]
    exact (by linarith only [Real.log_two_lt_d9] : log (2:ℝ) ≤ 34.5).trans hu
  have h := averaged_principal hh 5 center (1.421e-6) hlog hb
  have hd : exp (-U) ≤ 1.1e-15 := by
    have hE := half_decay hu (le_rfl : (1/2:ℝ) ≤ 1/2)
    have hp := mul_le_mul hE hE (exp_pos _).le (by norm_num : (0:ℝ)≤3.24e-8)
    rw [←exp_add] at hp
    have he : (center-6*CurrentBoxSix.halfWidth)*(1/2-1)+
          (center-6*CurrentBoxSix.halfWidth)*(1/2-1) = -U := by dsimp [U]; ring
    rw [he] at hp
    linarith only [hp]
  rw [show (↑(5:ℕ):ℝ)+1=6 by norm_num] at h
  change _ ≤ 1.421e-6+(1/CurrentBoxSix.halfWidth+3)*(4*exp (-U)) at h
  apply h.trans
  dsimp [CurrentBoxSix.halfWidth]
  linarith only [hd]

end CurrentLowSix
end

/-! Ordinate-mass bounds from the Hadamard identity and the explicit zero count
in the verified community module Task636e1b9182c92dbd48d71a41. -/
noncomputable section
namespace CurrentMidAbelMass
open Real Complex Finset MertensBox MertensCountedBand MertensWeightedSecant
open SchoenfeldRH
private theorem plain_mass (F : Finset ℂ)
    (hf : ∀ z ∈ F, 0 < z.re ∧ z.re<1 ∧ riemannZeta z=0) :
    (∑ z ∈ F, ordinateMass z) ≤ 2 / 39 := by
  classical
  let X := F.subtype (fun z => riemannXi z = 0)
  have hXi {z : ℂ} (hz : z ∈ F) : riemannXi z = 0 :=
    (XiZetaOrder.zero_iff riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
      z ⟨(hf z hz).1,(hf z hz).2.1⟩).mp (hf z hz).2.2
  have hs : (∑ z ∈ X, (analyticOrderNatAt riemannXi z.val:ℝ)/z.val.im^2) =
      ∑ z ∈ F, (analyticOrderNatAt riemannXi z:ℝ)/z.im^2 := by
    apply Finset.sum_subtype_of_mem (fun z : ℂ => (analyticOrderNatAt riemannXi z:ℝ)/z.im^2)
    exact fun _ hz => hXi hz
  have he : (∑ z ∈ F, ordinateMass z) = ∑ z ∈ F, (analyticOrderNatAt riemannXi z:ℝ)/z.im^2 := by
    apply sum_congr rfl
    intro z hz
    rw [ordinateMass,sq_abs,XiZetaOrder.order_eq riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) differentiable_riemannXi z
      ⟨(hf z hz).1,(hf z hz).2.1⟩]
  rw [he,←hs]
  apply (MertensLowZero.ordinate_square_budget _).le

private def rounded (q : ℚ) : ℚ := (⌈q*10^23⌉ : ℤ)/(10^23 : ℚ)
private theorem le_rounded (q : ℚ) : q ≤ rounded q :=
  (le_div_iff₀ (by norm_num)).mpr (Int.le_ceil _)

private def cap (n : ℕ) : ℚ := if 177 ≤ n then countCapQ n else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 9000000 in
private theorem cap_sum : (∑ n ∈ Ico 16 800, rounded (cap n)) ≤ (108 / 10^8 : ℚ) := by
  decide +kernel

private theorem cap_sum_real : (∑ n ∈ Ico 16 800, (cap n : ℝ)) ≤ 1.08e-6 := by
  have h := (Finset.sum_le_sum (fun n (_ : n ∈ Ico 16 800) => le_rounded (cap n))).trans cap_sum
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  convert hr using 1; norm_num

theorem full_mass : ∑' z : CriticalZero, mass z ≤ 0.052 := by
  apply Real.tsum_le_of_sum_le mass_nonneg
  intro F
  classical
  let Z := F.image (fun z : CriticalZero => z.val)
  have crit (z : ℂ) (hz : z∈Z) : 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact w.property
  have hs := (plain_mass Z crit).trans (by norm_num : (2:ℝ)/39 ≤ 0.052)
  dsimp only [Z] at hs
  rw [Finset.sum_image (g:=fun z : CriticalZero => z.val) (fun _ _ _ _ he => Subtype.ext he)] at hs
  exact hs

private theorem high_capped (F : Finset ℂ)
    (hF : ∀ z∈F, 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 ∧ H < |z.im| ∧ |z.im| ≤ cutHeight) :
    ∑ z∈F, ordinateMass z ≤ 1.08e-6 := by
  apply le_trans _ cap_sum_real
  apply sum_bands F grid ordinateMass (fun n => (cap n : ℝ))
    (fun z hz => by rw [grid_start]; linarith only [(hF z hz).2.2.2.1, (by norm_num [H] : (4:ℝ)<H)])
    (fun z hz => by rw [grid_end]; exact (hF z hz).2.2.2.2)
    (fun n _ => grid_mono (by omega))
  intro n hn
  rw [grid_next]
  let B := band F (grid n) (upper n)
  have mem {z : ℂ} (hz : z∈B) : z∈F ∧ grid n < |z.im| ∧ |z.im| ≤ upper n := Finset.mem_filter.mp hz
  by_cases hs : 177 ≤ n
  · have hg : 3 ≤ grid n := by linarith only [grid_ge_four hn]
    have hc := ordinate_mass_le hg (grid_le_upper n) B (fun z hz => by
      obtain ⟨ha,hb,hζ,_⟩ := hF z (mem hz).1
      exact ⟨ha,hb,(mem hz).2.1,(mem hz).2.2,hζ⟩)
    simp only [cap,ite_eq_left hs]
    exact hc.trans ((rational_count_cap (by linarith) (grid_le_upper n) (log_upper_le n)).trans_eq (countCap_eq n).symm)
  · have hl : upper n ≤ H := by
      rw [←grid_next]
      apply (grid_mono (show n+1 ≤ 177 by omega)).trans
      norm_num [H,grid_eq,show Nat.mod 177 8 = 1 by decide]
    have he : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z hz =>
      (not_lt_of_ge ((mem hz).2.2.trans hl)) (hF z (mem hz).1).2.2.2.1)
    change (∑ z∈B, _) ≤ _
    simp [he,cap,hs]

set_option maxRecDepth 5000 in
theorem high_mass : ∑' z : CriticalZero, highMass z ≤ 1.081e-6 := by
  apply Real.tsum_le_of_sum_le highMass_nonneg
  intro F
  classical
  let A := F.filter (fun z : CriticalZero => H < |z.val.im|)
  let Z := A.image (fun z : CriticalZero => z.val)
  have crit (z : ℂ) (hz : z∈Z) : 0<z.re ∧ z.re<1 ∧ riemannZeta z=0 ∧ H < |z.im| := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨w.property.1,w.property.2.1,w.property.2.2,(mem_filter.mp hw).2⟩
  let G := Z.filter (fun z => |z.im| ≤ cutHeight)
  let U := Z.filter (fun z => ¬ |z.im| ≤ cutHeight)
  have lower : ∑ z∈G, ordinateMass z ≤ 1.08e-6 := high_capped _ (fun z hz => by
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,hζ,hh⟩ := crit z hm
    exact ⟨ha,hb,hζ,hh,hl⟩)
  have hT : 3 ≤ cutHeight := by norm_num [cutHeight]
  have hupper := MertensDyadic.tail_mass cutHeight hT U (fun z hz => by
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    obtain ⟨ha,hb,hζ,_⟩ := crit z hm
    have hu : ¬ |z.im| ≤ cutHeight := hl
    exact ⟨ha,hb,hζ,lt_of_not_ge hu⟩)
  have hlog : Real.log cutHeight ≤ 70 := by
    rw [show cutHeight = (2:ℝ)^100 by rfl,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have upper : ∑ z∈U, ordinateMass z ≤ 1e-9 := hupper.trans
    ((div_le_div_of_nonneg_right (by linarith : 2*(Real.log cutHeight+5) ≤ 150)
       (by norm_num [cutHeight])).trans (by norm_num [cutHeight]))
  have small : ∑ z∈Z, ordinateMass z ≤ 1.081e-6 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Z (fun z => |z.im| ≤ cutHeight) ordinateMass
    change ∑ z∈G, ordinateMass z + ∑ z∈U, ordinateMass z = _ at hsplit
    linarith only [lower,upper,hsplit]
  dsimp only [Z] at small
  rw [Finset.sum_image (g:=fun z : CriticalZero => z.val) (fun _ _ _ _ he => Subtype.ext he)] at small
  unfold highMass
  rw [←Finset.sum_filter]
  exact small

end CurrentMidAbelMass
end

/-! The signed Abel transfer adapts the verified MertensBox arguments in
Task636e1b9182c92dbd48d71a41. The increased kernel constants give the bound
on the lower logarithmic range starting at 33. -/
namespace CurrentMidAbelLow
open Real MertensBox GoldbachMertensSource MeasureTheory Filter Set Topology
open scoped Interval
noncomputable section

def MidRectangle : Prop := ∀ z : CriticalZero, |z.val.im| ≤ H → z.val.re ≤ 0.53

theorem low_exp_33 {u : ℝ} (hu : 0≤u) (box : MidRectangle) {z : CriticalZero} (hz : |z.val.im|≤boxHeight) :
    Real.exp ((z.val.re-1)*u) ≤ Real.exp ((-0.47)*u) := by
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (box z hz) hu]

theorem abs_logQ_33 {u : ℝ} (hu : 33≤u) (box : MidRectangle) :
    |logQ u| ≤ 4*Real.exp (-u) + 0.052*Real.exp ((-0.47)*u) + 1.081e-6 := by
  have h0 : 0≤u := by linarith
  have h2 : Real.log 2 ≤ u := by linarith only [hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := Real.exp_pos ((-0.47)*u)
  have hmajor (z : CriticalZero) : ‖spectralTerm u z‖ ≤ Real.exp ((-0.47)*u)*mass z + highMass z := by
    by_cases hz : boxHeight < |z.val.im|
    · rw [highMass,ite_eq_left hz]
      exact (norm_term_mass h0 z).trans (le_add_of_nonneg_left (mul_nonneg he.le (mass_nonneg z)))
    · rw [highMass,ite_eq_right hz,add_zero,norm_term_factor,mul_comm]
      exact mul_le_mul (low_exp_33 h0 box (le_of_not_gt hz)) (amp_le z) (norm_nonneg _) he.le
  have hbound := (mass_summable.mul_left (Real.exp ((-0.47)*u))).add highMass_summable
  have hn := hbound.of_nonneg_of_le (fun z => norm_nonneg _) hmajor
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hmajor hbound)
  rw [(mass_summable.mul_left (Real.exp ((-0.47)*u))).tsum_add highMass_summable,tsum_mul_left] at hsum
  obtain ⟨_, hq,hr⟩ := log_expansion h2
  rw [hq]
  calc
    _ ≤ |(∑' z,spectralTerm u z).re|+|logRemainder u| := by
      simpa only [abs_neg] using abs_add_le (-(∑' z,spectralTerm u z).re) (logRemainder u)
    _ ≤ _ := by linarith only [Complex.abs_re_le_norm (∑' z,spectralTerm u z), hsum,
      mul_le_mul_of_nonneg_left CurrentMidAbelMass.full_mass he.le, CurrentMidAbelMass.high_mass, hr]

theorem signed_abel_frequency_33 {u v : ℝ} (hu : 33 ≤ u) (huv : u ≤ v) (w : ℂ)
    (hre : w.re ≤ 0) (him : 0 < |w.im|) :
    u*‖∫ t in u..v, (abelCoeff t : ℂ)*Complex.exp (w*(t:ℂ))‖ ≤
        4.2*exp (w.re*u)/|w.im| := by
  let dc := fun t : ℝ => -2/t^2-6/t^3-6/t^4
  have tp {t : ℝ} (ht : t∈Icc u v) : 0 < t := by linarith [ht.1]
  have hh := oscillatory_interval huv w hre him abelCoeff dc (fun t ht => by
    have h := tp ht
    have d1 := (hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id t) h.ne'
    have d2 := (hasDerivAt_const t (3:ℝ)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 h.ne')
    have d3 := (hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id t).pow 3) (pow_ne_zero 3 h.ne')
    convert (d1.add d2).add d3 using 1
    all_goals first | rfl | (dsimp [dc,abelCoeff]; field_simp [h.ne']; ring))
    (fun t ht => by
      have hp := tp ht
      apply ContinuousAt.continuousWithinAt
      dsimp [dc]; fun_prop (disch := positivity))
    (fun t ht => by have hp := tp ht; unfold abelCoeff; positivity)
    (fun t ht => by
      have hp := tp ht
      dsimp [dc]
      have h2 : 0 ≤ 2/t^2 := by positivity
      have h3 : 0 ≤ 6/t^3 := by positivity
      have h4 : 0 ≤ 6/t^4 := by positivity
      rw [neg_div]
      linarith only [h2,h3,h4])
  have hfac : 2*u*abelCoeff u ≤ 4.2 := by
    have hp : 0 < u := by linarith
    unfold abelCoeff
    field_simp
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu) hp.le]
  apply (mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ u)).trans
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ him.le
  linarith only [mul_le_mul_of_nonneg_right hfac (exp_pos (w.re*u)).le]

theorem kernel_weight_33 {u t : ℝ} (hu : 33≤u) (hut : u≤t) : u*logKernel t ≤ 2.1 := by
  have hp : 0<t := by linarith
  apply (mul_le_mul_of_nonneg_right hut (kernel_nonneg hp)).trans
  have he : t*logKernel t = 2+3/t+2/t^2 := by unfold logKernel; field_simp
  rw [he]; field_simp
  have ht := hu.trans hut
  nlinarith only [ht,mul_le_mul_of_nonneg_right ht hp.le]

private theorem kernel_le_one_33 {t : ℝ} (ht : 33≤t) : logKernel t ≤ 1 := by
  have h := kernel_weight_33 ht le_rfl
  have hn := kernel_nonneg (by linarith : 0<t)
  nlinarith only [mul_le_mul_of_nonneg_right ht hn,h]

theorem kernel_cont_33 {u v : ℝ} (hu : 33≤u) : ContinuousOn logKernel (Icc u v) := by
  intro t ht
  have hn : t ≠ 0 := by linarith only [ht.1,hu]
  unfold logKernel
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := first | assumption | exact pow_ne_zero _ hn))

theorem geom_cont_33 {u v : ℝ} (hu : 33≤u) (z : CriticalZero) : ContinuousOn (geom z) (Icc u v) :=
  (Complex.continuous_ofReal.comp_continuousOn (kernel_cont_33 hu)).mul (term_cont z).continuousOn

private theorem geom_major_33 {t : ℝ} (ht : 33≤t) (z : CriticalZero) : ‖geom z t‖ ≤ mass z := by
  have hp : 0<t := by linarith
  rw [geom, norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg hp)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (kernel_le_one_33 ht)).trans (norm_term_mass hp.le z)

theorem spectral_series_swap_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) :
    (∫ t in u..v, (logKernel t : ℂ)*(∑' z,spectralTerm t z)) =
      ∑' z, ∫ t in u..v, geom z t :=
  spectral_swap_test (by linarith) huv (fun t=>(logKernel t:ℂ))
    ((Complex.continuous_ofReal.comp_continuousOn (kernel_cont_33 hu)).intervalIntegrable_of_Icc huv)

theorem norm_summable_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) :
    Summable (fun z => ‖∫ t in u..v, geom z t‖) := by
  apply (mass_summable.mul_left (v-u)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  calc
    _ ≤ ∫ t in u..v, mass z := by
      apply intervalIntegral.norm_integral_le_of_norm_le huv _ intervalIntegrable_const
      filter_upwards with t ht
      exact geom_major_33 (hu.trans ht.1.le) z
    _ = _ := by simp [intervalIntegral.integral_const]

theorem frequency_term_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) (z : CriticalZero) :
    u*‖∫ t in u..v, geom z t‖ ≤ mass z*(4.2*exp ((z.val.re-1)*u)/|z.val.im|) := by
  have hp := (show (0:ℝ)<6 by norm_num).trans (ordinate_gt_six z)
  have h := signed_abel_frequency_33 hu huv (z.val-1)
    (by simpa using sub_nonpos.mpr z.property.2.1.le) (by simpa using hp)
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at h
  have he (t : ℝ) : geom z t =
      amp z*((abelCoeff t:ℂ)*Complex.exp ((z.val-1)*(t:ℂ))) := by
    unfold geom
    rw [spectralTerm_eq]
    change _ * (amp z*_) = amp z*((logKernel t:ℂ)*_)
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,norm_mul,←mul_assoc,mul_comm u, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (amp_le z) (by positivity))

theorem integrated_spectral_norm_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) (box : MidRectangle) :
    u*‖∫ t in u..v, (logKernel t : ℂ)*(∑' z,spectralTerm t z)‖ ≤
      4.2*(0.052*exp ((-0.47)*u)/6 + (1.081e-6)/boxHeight) := by
  have hp : 0<u := by linarith
  let A := 4.2*exp ((-0.47)*u)/6
  let B : ℝ := 4.2/boxHeight
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by norm_num [B,boxHeight]
  let I := fun z => ∫ t in u..v,geom z t
  have hmajor (z : CriticalZero) : u*‖I z‖ ≤ A*mass z+B*highMass z := by
    apply (frequency_term_33 hu huv z).trans
    have hg := ordinate_gt_six z
    have hn := mass_nonneg z
    by_cases hz : boxHeight < |z.val.im|
    · rw [highMass,ite_eq_left hz]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hA hn))
      rw [mul_comm B]
      apply mul_le_mul_of_nonneg_left _ hn
      apply div_le_div₀ (by norm_num) _ (by norm_num [boxHeight]) hz.le
      have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr z.property.2.1.le) hp.le)
      linarith only [he]
    · rw [highMass,ite_eq_right hz,mul_zero,add_zero,mul_comm A]
      apply mul_le_mul_of_nonneg_left _ hn
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (low_exp_33 hp.le box (le_of_not_gt hz)) (by norm_num)) (by norm_num) hg.le
  have hsum := norm_summable_33 hu huv
  change Summable (fun z => ‖I z‖) at hsum
  have hbd := (hsum.mul_left u).tsum_le_tsum hmajor
    ((mass_summable.mul_left A).add (highMass_summable.mul_left B))
  rw [(mass_summable.mul_left A).tsum_add (highMass_summable.mul_left B),tsum_mul_left,tsum_mul_left,
    tsum_mul_left] at hbd
  rw [spectral_series_swap_33 hu huv]
  calc
    _ ≤ u*(∑' z,‖I z‖) := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum) hp.le
    _ ≤ A*(∑' z,mass z)+B*(∑' z,highMass z) := hbd
    _ ≤ A*0.052+B*(1.081e-6) :=
      by linarith only [mul_le_mul_of_nonneg_left CurrentMidAbelMass.full_mass hA, mul_le_mul_of_nonneg_left CurrentMidAbelMass.high_mass hB]
    _ = _ := by dsimp [A,B]; ring

private theorem exp_integral_33 {u v : ℝ} : (∫ t in u..v, exp (-t)) = exp (-u)-exp (-v) := by
  rw [intervalIntegral.integral_comp_neg,integral_exp]

/-- The non-spectral remainder in the integrated explicit formula is absolutely
integrable with an exponentially small bound on every finite tail. -/
theorem remainder_weighted_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) :
    u*|∫ t in u..v, logKernel t*logRemainder t| ≤ 8.4*exp (-u) := by
  have up : 0<u := by linarith
  have he (t : ℝ) (ht : t∈Ioc u v) :
      |u*(logKernel t*logRemainder t)| ≤ 8.4*exp (-t) := by
    have hp := up.trans ht.1
    have hlo : log 2≤t := by linarith only [ht.1,hu, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hq := (log_expansion hlo).2.2
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg up.le (kernel_nonneg hp))]
    calc
      _ ≤ (2.1:ℝ)*(4*exp (-t)) := mul_le_mul (kernel_weight_33 hu ht.1.le) hq (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ = ‖∫ t in u..v,u*(logKernel t*logRemainder t)‖ := by
      rw [intervalIntegral.integral_const_mul,Real.norm_eq_abs,abs_mul,abs_of_pos up]
    _ ≤ ∫ t in u..v, 8.4*exp (-t) := by
      apply intervalIntegral.norm_integral_le_of_norm_le huv _ ((show Continuous
        (fun t : ℝ => (8.4:ℝ)*exp (-t)) by fun_prop).intervalIntegrable u v)
      filter_upwards with t ht
      simpa only [Real.norm_eq_abs] using he t ht
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul,exp_integral_33]; nlinarith only [exp_pos (-v),exp_pos (-u)]

noncomputable def tailBudget_33 (u : ℝ) : ℝ :=
  4.2*(0.052*exp ((-0.47)*u)/6 + (1.081e-6)/boxHeight) + 8.4*exp (-u)

theorem finite_signed_tail_of_bound_33 {u v B : ℝ} (hu : 33≤u) (huv : u≤v)
    (hspectral : u*‖∫ t in u..v, (logKernel t:ℂ)*(∑' z,spectralTerm t z)‖ ≤ B) :
    u*|∫ t in u..v, logKernel t*logQ t| ≤ B + 8.4*exp (-u) := by
  have up : 0<u := by linarith
  let S := fun t : ℝ => ∑' z,spectralTerm t z
  let F := fun t : ℝ => (logKernel t : ℂ)*S t
  have Scont : ContinuousOn S (Icc u v) := sum_cont up.le
  have Fcont : ContinuousOn F (Icc u v) :=
    (Complex.continuous_ofReal.comp_continuousOn (kernel_cont_33 hu)).mul Scont
  have re_integral : (∫ t in u..v, F t).re = ∫ t in u..v, logKernel t * (S t).re := by
    simp_rw [intervalIntegral.integral_of_le huv]
    have hi : IntegrableOn F (Ioc u v) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp (Fcont.intervalIntegrable_of_Icc huv)
    simpa only [RCLike.re_eq_complex_re,F,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using (integral_re hi).symm
  have hR : IntervalIntegrable (fun t => logKernel t*logRemainder t) volume u v :=
    ((kernel_cont_33 hu).mul (remainder_cont up.le)).intervalIntegrable_of_Icc huv
  have hS : IntervalIntegrable (fun t => logKernel t*(S t).re) volume u v :=
    ((kernel_cont_33 hu).mul (Complex.continuous_re.comp_continuousOn Scont)).intervalIntegrable_of_Icc huv
  have eq : (∫ t in u..v, logKernel t*logQ t) = (∫ t in u..v, logKernel t*logRemainder t) -
      (∫ t in u..v, F t).re := by
    rw [re_integral,← intervalIntegral.integral_sub hR hS]
    apply intervalIntegral.integral_congr
    intro t _
    change logKernel t * logQ t = logKernel t * (logQ t+(S t).re)-logKernel t*(S t).re
    ring
  rw [eq]
  have hspec := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (∫ t in u..v, F t)) up.le).trans
    hspectral
  calc
    _ ≤ u*(|∫ t in u..v,logKernel t*logRemainder t| + |(∫ t in u..v,F t).re|) := by
      apply mul_le_mul_of_nonneg_left _ up.le
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (∫ t in u..v,logKernel t*logRemainder t) 0 (∫ t in u..v,F t).re)
    _ ≤ B + 8.4*exp (-u) := by
      linarith only [remainder_weighted_33 hu huv,hspec]

theorem finite_signed_tail_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) (box : MidRectangle) :
    u*|∫ t in u..v, logKernel t*logQ t| ≤ tailBudget_33 u :=
  finite_signed_tail_of_bound_33 hu huv (integrated_spectral_norm_33 hu huv box)

/-- Uniform finite-endpoint estimation together with the separately proved
signed Abel limit. No absolute-convergence premise on the improper integral. -/
theorem infinite_signed_tail_33 {u : ℝ} (hu : 33≤u) (box : MidRectangle) :
    u*|logEnd u/u-E₂Λ (exp u)| ≤ tailBudget_33 u := by
  have hlog : log 2 ≤ u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (tendsto_const_nhds (x:=u)).mul (log_abel_limit hlog).abs
  exact le_of_tendsto h ((eventually_ge_atTop u).mono (fun v hv => finite_signed_tail_33 hu hv box))

theorem abs_logQ_div_33 {u : ℝ} (hu : 33≤u) (box : MidRectangle) :
    |logQ u/u| ≤ (4*exp (-u)+0.052*exp ((-0.47)*u)+1.081e-6)/u := by
  have up : 0<u := by linarith
  rw [abs_div,abs_of_pos up]
  exact div_le_div_of_nonneg_right (abs_logQ_33 hu box) up.le

theorem signed_abel_lower_of_bounds_33 {u P B : ℝ} (hu : 33≤u)
    (hpoint : |logQ u/u| ≤ P) (htail : u*|logEnd u/u-E₂Λ (exp u)| ≤ B) :
    logRate u + 3*logQ u - (P+B) ≤ u*E₂Λ (exp u) := by
  have up : 0<u := by linarith
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (logEnd u/u-E₂Λ (exp u))) up.le).trans htail
  have he : u*(logEnd u/u-E₂Λ (exp u)) =
      logRate u+3*logQ u+logQ u/u-u*E₂Λ (exp u) := by
    unfold logEnd; field_simp; ring
  rw [he] at hh
  linarith only [(abs_le.mp hpoint).1,hh]

theorem signed_abel_lower_33 {u : ℝ} (hu : 33≤u) (box : MidRectangle) :
    logRate u+3*logQ u -
      ((4*exp (-u)+0.052*exp ((-0.47)*u)+1.081e-6)/u + tailBudget_33 u) ≤
      u*E₂Λ (exp u) :=
  signed_abel_lower_of_bounds_33 hu (abs_logQ_div_33 hu box) (infinite_signed_tail_33 hu box)

theorem abs_logQ_weights_33 {u : ℝ} (hu : 33≤u) :
    |logQ u| ≤ 4*exp (-u)+∑' z, damp u z := by
  have hu2 : log 2≤u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hds := damp_summable (by linarith : 0≤u)
  have hm (z : CriticalZero) : ‖spectralTerm u z‖ ≤ damp u z := by
    rw [norm_term_factor]
    exact mul_le_mul_of_nonneg_right (amp_le z) (exp_pos _).le
  have hn := hds.of_nonneg_of_le (fun z => norm_nonneg _) hm
  have hsum := (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hm hds)
  obtain ⟨_,hq,hr⟩ := log_expansion hu2
  rw [hq]
  calc
    _ ≤ |(∑' z,spectralTerm u z).re|+|logRemainder u| := by
      simpa only [abs_neg] using abs_add_le (-(∑' z,spectralTerm u z).re) (logRemainder u)
    _ ≤ _ := by linarith only [Complex.abs_re_le_norm (∑' z,spectralTerm u z), hsum,hr]

theorem spectral_norm_weights_33 {u v : ℝ} (hu : 33≤u) (huv : u≤v) :
    u*‖∫ t in u..v,(logKernel t:ℂ)*(∑' z,spectralTerm t z)‖ ≤ 4.2*∑' z, osc u z := by
  have up : 0≤u := by linarith
  let I := fun z => ∫ t in u..v,geom z t
  have hm (z : CriticalZero) : u*‖I z‖ ≤ 4.2*osc u z := by
    apply (frequency_term_33 hu huv z).trans_eq
    unfold osc damp
    ring
  have hn := norm_summable_33 hu huv
  change Summable (fun z => ‖I z‖) at hn
  have h := (hn.mul_left u).tsum_le_tsum hm ((osc_summable up).mul_left 4.2)
  rw [tsum_mul_left,tsum_mul_left] at h
  rw [spectral_series_swap_33 hu huv]
  exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) up).trans h

theorem infinite_tail_weights_33 {u : ℝ} (hu : 33≤u) :
    u*|logEnd u/u-E₂Λ (exp u)| ≤ 4.2*(∑' z, osc u z)+8.4*exp (-u) := by
  have hlog : log 2 ≤ u := by linarith only [hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := (tendsto_const_nhds (x:=u)).mul (log_abel_limit hlog).abs
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop u] with v hv
  exact finite_signed_tail_of_bound_33 hu hv (spectral_norm_weights_33 hu hv)

/-- Nonuniform one-sided signed Abel bound, with the exact per-zero weights.
For an independent summable majorant, bound the two sums term by term. -/
theorem signed_abel_lower_weights_33 {u : ℝ} (hu : 33≤u) :
    logRate u+3*logQ u -
      ((4*exp (-u)+∑' z, damp u z)/u + (4.2*(∑' z, osc u z)+8.4*exp (-u))) ≤
      u*E₂Λ (exp u) := by
  have up : 0<u := by linarith
  apply signed_abel_lower_of_bounds_33 hu _ (infinite_tail_weights_33 hu)
  rw [abs_div,abs_of_pos up]
  exact div_le_div_of_nonneg_right (abs_logQ_weights_33 hu) up.le


theorem signed_lower {u : ℝ} (hu : 34.5 ≤ u) (hrect : MidRectangle) :
    logRate u+3*logQ u - 3.6e-8 ≤ u*E₂Λ (exp u) := by
  have hp : 0 < u := by linarith
  have ht := signed_abel_lower_33 (by linarith : 33 ≤ u) hrect
  have hbase (n : ℕ) : (2.718:ℝ)^n ≤ exp n := by
    rw [←exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
  have hdec : exp ((-0.47)*u) ≤ 9.4e-8 := by
    have hlo : (9.4e-8:ℝ)⁻¹ ≤ exp (16+0.215) := by
      rw [exp_add]
      calc _ ≤ (2.718:ℝ)^16*1.215 := by norm_num
           _ ≤ _ := mul_le_mul (hbase 16) (by linarith only [add_one_le_exp (0.215:ℝ)]) (by norm_num) (exp_pos _).le
    calc _ ≤ exp (-(16+0.215)) := exp_le_exp.mpr (by linarith)
         _ ≤ _ := by rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]; exact hlo
  have hrem : exp (-u) ≤ 2e-15 := by
    calc _ ≤ exp (-34) := exp_le_exp.mpr (by linarith)
         _ ≤ _ := by
           rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
           exact (by norm_num : (2e-15:ℝ)⁻¹ ≤ 2.718^34).trans (hbase 34)
  have hpoint : (4*exp (-u)+0.052*exp ((-0.47)*u)+1.081e-6)/u ≤ 3.15e-8 := by
    apply (div_le_iff₀ hp).2
    linarith only [hu,hdec,hrem]
  unfold tailBudget_33 boxHeight at ht
  linarith only [ht,hpoint,hdec,hrem]
end
end CurrentMidAbelLow

namespace CurrentMidCertificateBridge
open MertensBox

-- Signature of the kernel theorem in smmercuri/zeta, height 100000300.
theorem smaller_rectangle {T H : ℝ} (hHT : H < T)
    (cert : ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n+1)) →
      s ≠ 1 → |s.im| < T → s.re = 1/2) (z : CriticalZero) (hz : |z.val.im| ≤ H) :
    z.val.re = 1/2 := by
  apply cert z.val z.property.2.2 _ _ (hz.trans_lt hHT)
  · rintro ⟨n,hn⟩
    have e := congrArg Complex.re hn
    simp at e
    have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    linarith only [e,hn',z.property.1]
  · intro he
    have e := congrArg Complex.re he
    simp at e
    linarith only [e,z.property.2.1]

end CurrentMidCertificateBridge

namespace CurrentBoxJoin
open Real MeasureTheory Finset MertensBox GoldbachMertensSource ExplicitReciprocalTail
noncomputable section

private theorem lower_log {x : ℝ} (hx : (10:ℝ)^15 < x) : (34.53:ℝ) ≤ log x := by
  have h10 : (2.302:ℝ) ≤ log 10 := by
    rw [log_ten_eq]
    linarith only [log_two_gt_d9,log_five_gt_d9]
  have hh := Real.log_le_log (by positivity : (0:ℝ)<10^15) hx.le
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [h10,hh]

theorem lower_of_inputs
    (principal : ∀ center : ℝ, 34.5 ≤ center-6*(2e-7:ℝ) →
      |boxes (2e-7:ℝ) (fun v => logRate v+3*logQ v) 6 center| ≤ 1.46e-6)
    (abel : ∀ v : ℝ, 34.5 ≤ v → logRate v+3*logQ v-3.6e-8 ≤ v*E₂Λ (exp v)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  dsimp only
  intro x hx
  let L := log x
  let center := L-1.2e-6
  have hx0 : 0 < x := by linarith only [hx]
  have hL : 34.53 ≤ L := lower_log hx
  have hcent : 34.5 ≤ center-6*(2e-7:ℝ) := by dsimp [center]; linarith only [hL]
  have ha : 0<(2e-7:ℝ) := by norm_num
  have hmain := principal center hcent
  let f := fun v : ℝ => logRate v+3*logQ v
  have hfi : OnIntervals f := fun s t => (logRate_integrable s t).add
    ((logQ_continuous.intervalIntegrable s t).const_mul 3)
  have hci : OnIntervals (fun _ : ℝ => -3.6e-8) := fun _ _ => intervalIntegrable_const
  have hbox := boxes_mono ha (fun s t => (hfi s t).add (hci s t)) scaled_error_intervals 6 center (by
    intro v hv
    have hv' : 34.5 ≤ v := hcent.trans (by simpa only [Nat.cast_ofNat] using hv.1)
    simpa only [f,scaledError,sub_eq_add_neg] using abel v hv')
  rw [boxes_add hfi hci,boxes_const ha] at hbox
  change boxes (2e-7:ℝ) f 6 center + -3.6e-8 ≤ _ at hbox
  change |boxes (2e-7:ℝ) f 6 center| ≤ _ at hmain
  have hav : -(1.763e-6:ℝ) ≤ boxes (2e-7:ℝ) scaledError 6 center := by
    linarith only [(abs_le.mp hmain).1,hbox]
  have hs := CurrentLowBoxes.strict_from_left_average (L:=L) (by linarith only [hL]) hav
  simpa only [L,mertensConstant,strictSum,exp_log hx0] using hs

end
end CurrentBoxJoin


namespace CurrentBoxJoin

open Real MertensBox CurrentLowSpectrum
noncomputable section

theorem frozen_of_finite_zeros (cert : LowRectangle) : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  apply lower_of_inputs
  · intro center hc
    exact CurrentLowSix.principal_bound hc cert
  · intro u hu
    apply CurrentMidAbelLow.signed_lower hu
    intro z hz
    have hb : |z.val.im| ≤ height := by
      rw [height_value]
      exact hz.trans (by norm_num [H])
    have hβ := cert z.val z.property.1 z.property.2.1 z.property.2.2 hb
    linarith only [hβ]

-- Task636e1b9182c92dbd48d71a41 settles the bottom of the required rectangle.
theorem lowRectangle_of_remaining_zeros
    (cert : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 →
      14 < |s.im| → |s.im| ≤ 92274688 → s.re ≤ 1/2) : LowRectangle := by
  intro s h₀ h₁ hz hH
  by_cases hs : |s.im| ≤ 14
  · apply (MertensLowZero.re_eq_half_of_im_sq_le_196 h₀ h₁ hz _).le
    calc
      s.im ^ 2 = |s.im| ^ 2 := (sq_abs _).symm
      _ ≤ (14 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      _ = 196 := by norm_num
  · exact cert s h₀ h₁ hz (lt_of_not_ge hs) (by simpa only [height_value] using hH)

-- The certificate signature is from https://github.com/smmercuri/zeta/releases/tag/v1-1e8.
theorem frozen_of_certified_height
    (cert : ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
      s ≠ 1 → |s.im| < 100000300 → s.re = 1/2) : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  apply frozen_of_finite_zeros
  intro s h₀ h₁ hz hH
  let z : CriticalZero := ⟨s,h₀,h₁,hz⟩
  have h := CurrentMidCertificateBridge.smaller_rectangle
    (T:=100000300) (H:=height) (by rw [height_value]; norm_num) cert z hH
  exact h.le

-- This signature is proved by Alpöge and by the Sernau compact edition, commit 72fead10.
theorem frozen_of_riemannHypothesis (rh : RiemannHypothesis) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  exact frozen_of_certified_height (fun s hz hnontrivial hone _ => rh s hz hnontrivial hone)

end
end CurrentBoxJoin

-- Independent proof using the 4.36 port of the Alpöge result.
-- https://github.com/leanprover-community/riemann-hypothesis/pull/66
-- The Sernau editions independently supply the same final theorem.
theorem Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :=
  CurrentBoxJoin.frozen_of_riemannHypothesis riemannHypothesis
