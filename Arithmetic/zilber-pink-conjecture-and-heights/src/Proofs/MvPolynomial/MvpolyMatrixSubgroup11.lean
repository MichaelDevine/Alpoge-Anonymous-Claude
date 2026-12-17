import Proofs.MvPolynomial.MvpolyPolyMatrixEq86
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyMatrix194
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)
open aux_sym_9078.aux_sym_3096
variable {D : AuxStruct54} {M k w j : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} {Γ : Subgroup (aux_sym_5527 D.n)} {κ : Type}
theorem aux_lem_29975 (ch : N.aux_sym_8136) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_10261 : auxDef_369) (bp : AuxNs858)
    (fs : aux_sym_6529.matrixComplexNormDef_4) (aux_sym_641 : AuxNs1509) (aux_sym_3011 : auxDef_8152) (aux_sym_9439 : AuxNs6295) (pr : compactDef_4) : AuxNs6125 := by
  intro w₀ p₀ D₀ y₀ t₀ aux_sym_1945 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := aux_sym_641 n
  obtain ⟨c₃, H₃⟩ := aux_sym_9439 D₀ aux_sym_1945.aux_sym_10990.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 (j.le_succ.trans hj.ge)
  obtain ⟨e, he⟩ : aux_sym_4729.aux_sym_10314.aux_sym_5800 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := .aux_decl_157 <| show aux_sym_5800 _ from by pb
  refine ⟨e, (), trivial, fun D ι X t aux_sym_2891 hn aux_sym_10091 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨w, r₁, aux_sym_6643, aux_sym_3055, z₁, f₁, b₁⟩ := H₁ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := complex_lt_of_norm_lem lv fs p d aux_sym_6643 f₁ b₁
  replace H₂ := H₂ D X hn aux_sym_2891 aux_sym_10091.2.2.2.2.1 M w s p d aux_sym_6643 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.AuxStruct153 M' k (f i)) => H₃ D ι X _ _ k n f aux_sym_2891 hn aux_sym_10091 (aux_sym_5190 lv p) fun i => aux_lem_6526 (a i)
  replace he := he (X + M + 2) (by omega)
  have aux_sym_9616 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have aux_sym_2416 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have aux_sym_490 : ∀ k f, D.AuxStruct153 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ aux_lem_8273 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.aux_sym_8435 fun _ => 1 := ((aux_sym_10006 D).one_mem).1
  refine ⟨⟨aux_sym_2891, p, d, aux_sym_2416, le_trans (add_le_add (Nat.mul_le_mul_right _ aux_sym_3055) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => aux_sym_357 (fun i => Fin.cons (z y i) fun p => aux_decl_266 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => aux_sym_10982 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (aux_lem_1535 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (aux_sym_9616.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => compact_norm_le_lem_2 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C aux_sym_2416 aux_sym_490) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul aux_sym_9616 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ aux_sym_3055)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.AuxStruct153 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := aux_sym_3038 aux_sym_10261 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact aux_lem_6664 (aux_lem_8273 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v aux_sym_6589 using fun p => aux_sym_298.MatrixDetNs28.aux_decl_369 c hc ce (β p)
    replace aux_sym_6589 := fun p => (aux_sym_6589 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.aux_sym_8435 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g aux_sym_9350 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g aux_sym_9350
      obtain ⟨l, hl⟩ := sp f a
      have aux_sym_7858 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * aux_decl_266 D (β p) (z · i) y := fun p => by
        rw [← aux_eq_lem_3546 c aux_sym_9350 m, aux_sym_6589, ← e2 _ (b.2 p), ← aux_sym_6589, aux_eq_lem_3546 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((aux_sym_8271 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (aux_eq_lem_3546 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, aux_sym_7858, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (aux_decl_190 D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((aux_sym_8271 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, aux_sym_6589, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (compact_norm_le_lem_2 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (aux_eq_lem_11425 ch aux_sym_10256 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C aux_sym_2416 aux_sym_490) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := aux_sym_10261 D M p d
    obtain ⟨k', -, aux_sym_4002⟩ := b'.full
    have := aux_iff_lem_1079.1 (aux_sym_3011 D _ _ 0 k f g φ aux_sym_2891 (aux_sym_7269 aux_sym_1945.aux_sym_10990.2.1 aux_sym_10091) (aux_sym_5190 lv p) (aux_lem_6526 ((zero_add k).symm ▸ a)) (aux_lem_6526 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (aux_sym_4002 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, aux_sym_2902.aux_sym_10111 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), aux_sym_4804.aux_lem_5346 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ aux_sym_4150).symm
end aux_sym_6671.aux_sym_10278.J
