import Proofs.MvPolynomial.MvpolyMatrixRingHom11
import Proofs.NumberField.NumberFieldMatrixDetEq4
import Proofs.NumberField.NumberFieldMatrixLinearMapEq2

namespace AuxNs4304

open private eq_of_complex_continuous_lem_15 continuous_of_complex_lem_6 from Proofs.NumberField.NumberFieldMatrixLinearMapEq2
open private of_matrix_lem_237 from Proofs.Matrix.MatrixDetLinearMapEq12

section
open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K aux_sym_9917 aux_sym_9917.J aux_sym_9917.J.aux_sym_7615 aux_sym_4240 aux_sym_4240.aux_sym_7528
open MatrixLinearMapNs2 (aux_sym_151 aux_mem_lem_2119 aux_sym_6682 aux_eq_lem_15675)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {C : Type} [AddCommGroup C]
  {j : V (Fin g) →+ C} {σ : RingAut ℂ} {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ C}

private theorem matrix_linear_map_eq_zero_lem_2 (h : aux_sym_10526 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ (H : Matrix (Fin g) (Fin g) ℂ) (B : LinearMap.BilinForm ℝ (V (Fin g))) (u : V (Fin g) → aux_sym_6119 (Fin g) 4 → ℂ),
      H.IsHermitian ∧ (∀ a b, B a b = (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω b)).im) ∧ Continuous u ∧
      (∀ l, j l = 0 → ∀ a, u (a + l) =
        Complex.exp (Real.pi * (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω l) + aux_sym_106 H (aux_sym_5201 Ω l) (aux_sym_5201 Ω l) / 2)) • u a) ∧
      (∀ a a', φ ⟨σ, aux_decl_371 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω a b)) = c • u a') ∧ aux_sym_7730 j φ B σ := by
  classical
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : AuxNs420 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := MvpolyMatrixNs57.aux_sym_9014 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (aux_sym_5846 l) = 0 ↔ ‖P.symm (P (aux_sym_5846 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (aux_sym_151 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (aux_sym_151 g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (aux_mem_lem_2119 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, aux_decl_371 hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aux_sym_6281 {z a} : (z, a) ∈ G ↔ φ ⟨σ, aux_decl_371 hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : aux_sym_2711 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (aux_exists_lem_391 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (aux_exists_lem_391 h hσ a).1.elim fun a' k => ⟨P a', aux_sym_6281.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aux_sym_6281, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aux_sym_6281, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.aux_sym_5811 ⟨σ, aux_decl_371 hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aux_sym_6746, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := cg.aux_sym_1413
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (aux_sym_106 H (P a) (P b)).im)
    (fun _ _ _ => by simp [aux_sym_106, mulVec_add]) (fun _ _ _ => by simp [aux_sym_106, mulVec_smul])
    (fun _ _ _ => by simp [aux_sym_106]) fun _ _ _ => by simp [aux_sym_106]
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := aux_sym_1492 0 0 G.zero_mem
    exact (aux_lem_33308 h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  have int : aux_sym_7615.Int j A := fun a ha b hb => (aux_sym_3548.aux_sym_233 aux_sym_6746 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨H, A, ϑ ∘ P, aux_sym_6746.aux_sym_8293, fun a b => hP ▸ rfl, aux_sym_6746.diff.continuous.comp P.continuous,
    fun l hl a => (congrArg ϑ (map_add P a l)).trans (hP ▸ aux_sym_1323 (P l) ⟨l, hl, rfl⟩ (P a)),
    fun a a' k => aux_sym_1492 _ a (aux_sym_6281.2 (by rw [P.symm_apply_apply, k])), of_linear_map_lem_2 hσ int fun n n0 => ?_⟩
  obtain ⟨U, d, hU⟩ := aux_sym_4257 n n0
  have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
  exact ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, fun a ha => ⟨⟨aux_decl_371 hσ, (hU a ha).1⟩, fun b hb =>
    ((hU a ha).2.2 b hb).trans (by rw [← p a, ← p b]; rfl)⟩⟩

private theorem of_complex_continuous_lem_14 (h : aux_sym_10526 Ω j φ) (hσ : ∀ z ∈ K, σ (e z) = e z) {w : V (Fin g) → aux_sym_6119 (Fin g) 4 → ℂ}
    (hw : Continuous w) (period : ∀ l, j l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a)
    (k : ∀ a a', φ ⟨σ, aux_decl_371 hσ⟩ (j a) = j a' → ∃ c : ℂ, (fun b => σ (aux_sym_317 4 Ω (4 • a) b)) = c • w (4 • a')) :
    aux_sym_7730 j φ (aux_sym_6682 g) σ := by
  obtain ⟨H, B, u, aux_sym_8293, hB, hu, q₁, q₂, pair⟩ := matrix_linear_map_eq_zero_lem_2 h hσ
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨m, m₀, hm⟩ := h.ker.2
  have factor (a') : w a' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ u a' = c • w a' := by
    obtain ⟨a', rfl⟩ : ∃ x, 4 • x = a' := ⟨_, aux_eq_lem_1453 four_ne_zero a'⟩
    obtain ⟨a, _, ha⟩ := (aux_exists_lem_391 h hσ a').2
    obtain ⟨c, hc⟩ := k a a' ha
    obtain ⟨d, hd⟩ := q₂ (4 • a) (4 • a') (by rw [map_nsmul, map_nsmul, map_nsmul, ha])
    generalize 4 • a = a at hc hd
    have ne : (fun b => σ (aux_sym_317 4 Ω a b)) ≠ 0 := fun z =>
      h.sg.aux_ne_zero_lem_1108 (by decide) four_ne_zero a (funext fun b => by simpa using congrFun z b)
    have d₀ := left_ne_zero_of_smul (hd ▸ ne)
    exact ⟨right_ne_zero_of_smul (hc ▸ ne), d⁻¹ * c, mul_ne_zero (inv_ne_zero d₀) (left_ne_zero_of_smul (hc ▸ ne)),
      by rw [mul_smul, ← hc, hd, inv_smul_smul₀ d₀]⟩
  choose ne c c₀ hc using factor
  let β (l a : V (Fin g)) : ℂ := Real.pi * (aux_sym_106 H (aux_sym_5201 Ω a) (aux_sym_5201 Ω l) + aux_sym_106 H (aux_sym_5201 Ω l) (aux_sym_5201 Ω l) / 2) -
    Real.pi * Complex.I * (16 * sym a l)
  have hβ (l) : Continuous (β l) := by
    simp only [β, sym, aux_sym_106, ← hP]
    fun_prop
  have mult {l} (hl : j l = 0) (a) : c (a + 4 • l) = Complex.exp (β (4 • l) a) * c a := by
    have e := hc (a + 4 • l)
    rw [q₁ _ (by rw [map_nsmul, hl, smul_zero]), period l hl, hc, smul_smul, smul_smul] at e
    rw [Complex.exp_sub, div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact (smul_left_injective ℂ (ne _) e).symm
  refine aux_eq_lem_15675 (A := B) (A' := aux_sym_6682 g) (mul_ne_zero four_ne_zero m₀) (fun i i' => ?_) ▸ pair
  have key := eq_of_complex_continuous_lem_15 (continuous_of_complex_lem_6 hu hw ne hc) c₀ (hβ _) (hβ _) (mult (hm _ (aux_mem_lem_2119 i')))
    (mult (hm _ (aux_mem_lem_2119 i)))
  rw [mul_smul, mul_smul, hB]
  generalize 4 • m • aux_sym_151 g i = x at key
  generalize 4 • m • aux_sym_151 g i' = y at key
  have zero (a : V (Fin g)) : sym 0 a = 0 ∧ aux_sym_106 H (aux_sym_5201 Ω 0) (aux_sym_5201 Ω a) = 0 := ⟨by simp [sym], by simp [← hP, aux_sym_106]⟩
  simp only [β, zero, aux_sym_6445.aux_eq_lem_2536 (a := y) (b := x), MvpolyMatrixNs57.complex_eq_lem_631 aux_sym_8293 (aux_sym_5201 Ω x) (aux_sym_5201 Ω y)] at key
  replace key := congrArg Complex.im key
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  change _ = Real.pi * (16 * sym x y)
  simp at key
  linarith

end

open AuxNs2092.K Matrix SchemeGaloisNs

variable {K : AuxStruct297} [NumberField K] {A B : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g q k m m' : ℕ} {F : AuxNs4899 A e g}
  {F' : AuxNs4899 B e g} {Y : AuxNs852 g q m (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))}
  {Y' : AuxNs852 g q m' (aux_sym_3628 B (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))}

theorem AuxNs4899.AuxNs3886.of_exp_lem_10 (h : F.AuxNs3886 Y) {N T E χ}
    (map : ∀ a, Y.cover.map a = F.exp (N *ᵥ aux_sym_5201 Y.cover.Ω a)) (form : F.AuxNs2025 Y.cover.Ω N T E) (hχ : AuxNs947 χ)
    (s : AuxNs181 K) : AuxNs3118 (F.law s) (χ s) E E := by
  obtain ⟨⟨N', hN', map'⟩, mor⟩ := h
  have t : aux_sym_4240.aux_sym_7528.aux_sym_1065 (aux_sym_4240.aux_sym_7528.aux_sym_3836 A) Y.cover.Ω Y.cover.map := ⟨F.dim_eq, Y.cover.aux_sym_5808,
    ⟨fun a z => aux_sym_2950.T.aux_iff_lem_303.2 (Y.cover.integral a z), q, Y.cover.ne_zero, fun l hl =>
      (aux_sym_2950.T.aux_iff_lem_303.1 hl).elim fun l' k => k ▸ Y.cover.exponent l'⟩, _, F.parameter, F.exp, N',
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩, hN', map'⟩
  obtain ⟨φ, ga, h_step_35173, key⟩ := complex_eq_lem_703 t
  obtain ⟨σ, hσ⟩ := aux_sym_2950.T.complex_eq_of_ring_hom_lem_21 e s.1
  have fix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, s.2 z hz]
  choose L hL using fun b : aux_sym_6119 (Fin g) 4 => Y.aux_sym_2293.complex_eq_lem_380 (t := aux_sym_283 b) fun y hy => by
    obtain ⟨l, rfl⟩ := Y.cover.integral y hy
    rw [aux_sym_6445.aux_sym_10726, smul_smul, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_5543]
    generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = n
    exact ⟨4 * n, by push_cast; ring⟩
  have pair := of_complex_continuous_lem_14 ga fix (w := fun a b => ∑ i, σ (L b i) * Y.ψ i (4 • a))
    (continuous_pi fun b => continuous_finsetSum _ fun i _ => continuous_const.mul
      ((Y.aux_sym_2293.isTheta i).1.continuous_lem_6.comp (continuous_nsmul 4)))
    (fun l hl a => funext fun b => by
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← congrFun ((Y.aux_sym_2293.isTheta i).2 l hl) (4 • a), aux_sym_79, ← mul_assoc (ex _), ← aux_sym_6445.aux_lem_32162,
        smul_add, smul_smul, aux_eq_lem_2505, aux_eq_lem_1436, aux_eq_lem_1436, aux_sym_6445.aux_eq_lem_2536 (a := l),
        aux_sym_6445.eq_of_complex_lem_13 (t := 0) 0 (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043, one_mul]
      rfl)
    fun a a' ha => by
      obtain ⟨c, hc⟩ := Y.conjugate ⟨σ, aux_sym_9917.J.aux_sym_7615.aux_decl_371 fix⟩ a a' (.trans (aux_sym_3628.ext ((mor _ _).trans (h_step_35173 _ _).symm)) ha)
      refine ⟨c, funext fun b => ?_⟩
      rw [AuxNs2092.K.aux_sym_317, hL, Nat.cast_smul_eq_nsmul, smul_smul, smul_smul, dotProduct, map_sum, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_left_comm]
        exact congrArg _ (hc i)
  refine of_matrix_lem_237 fun n => (matrix_eq_of_linear_map_complex_lem (T := T.toLinearMap) hχ hσ
    (fun x => (map _).trans (congrArg F.exp (form.linear x))) form.form (fun x y => ?_)
    (key σ ⟨s.1, s.2⟩ _ hσ pair) n).imp fun _ h => h.2
  rw [show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec,
    dotProduct_smul, ← form.form]
  rfl

end AuxNs4304
