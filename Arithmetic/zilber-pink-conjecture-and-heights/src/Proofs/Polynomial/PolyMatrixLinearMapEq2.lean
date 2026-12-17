import Proofs.Polynomial.PolyMatrixSubmodule18
import Proofs.Polynomial.PolyMatrixDetEq40
import Proofs.Polynomial.PolyMatrixSubmoduleLt2
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_3199 Polynomial
open scoped Kronecker
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem eq_of_matrix_linear_map_lem {n : ℕ} (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {K : Type} [Field K] [CharZero K]
    (f : Matrix ι ι ℚ →ₐ[ℚ] Matrix κ κ ℚ) (f' : Matrix ι ι K →ₐ[K] Matrix κ κ K) (h : ∀ x, aux_sym_7848 K (f x) = f' (aux_sym_7848 K x))
    (x : aux_sym_3583 n K) : aux_sym_6249 (f.toLinearMap ∘ₗ ρ) K x = f' (aux_sym_6249 ρ K x) := by
  simp only [aux_sym_6249, Fintype.linearCombination_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (h _)
theorem aux_eq_lem_187 {X A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : X → A)
    (p : FreeAlgebra ℂ X) : FreeAlgebra.lift ℂ (fun x => f (g x)) p = f (FreeAlgebra.lift ℂ g p) :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (g := f.comp (FreeAlgebra.lift ℂ g)) (funext fun x => by simp)) p
abbrev aux_decl_328 (K : Type) [CommRing K] := aux_decl_102 (Equiv.refl (ι × Fin 2)) K
theorem aux_sym_3228 : ∃ i : Matrix (ι × Fin 2) (ι × Fin 2) ℚ, i * i = -1 ∧ iᵀ = -i ∧
    (∀ (K : Type) [Field K] [CharZero K] x, aux_sym_7848 K i * aux_decl_328 K x = aux_decl_328 K x * aux_sym_7848 K i) ∧
    ∀ (c : ℂ) x, (1 + c • aux_sym_7848 ℂ i) * aux_decl_328 ℂ x = 0 → x = 0 := by
  have q : ∀ (K : Type) [Field K] [CharZero K], aux_sym_7848 K ((1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0]) =
      (1 : Matrix ι ι K) ⊗ₖ aux_sym_7848 K !![0, -1; 1, 0] := fun K _ _ => by
    ext a b; by_cases h : a.1 = b.1 <;> simp [one_apply, h]
  have n : ∀ w : Matrix (Fin 2) (Fin 2) ℚ, (1 : Matrix ι ι ℚ) ⊗ₖ (-w) = -((1 : Matrix ι ι ℚ) ⊗ₖ w) := fun w => by ext; simp
  have d : ∀ (K : Type) [Field K] (x : Matrix ι ι K), aux_decl_328 K x = x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K) := fun _ _ _ => rfl
  refine ⟨(1 : Matrix ι ι ℚ) ⊗ₖ !![0, -1; 1, 0], ?_, ?_, fun K _ _ x => ?_, fun c x h => ?_⟩
  · rw [← mul_kronecker_mul, mul_one, ← one_kronecker_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [aux_sym_1691, transpose_one, ← n]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
  · rw [q, d, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]
  · rw [add_mul, one_mul, smul_mul_assoc, q, d, ← mul_kronecker_mul, one_mul, mul_one] at h
    ext a b
    simpa using congrFun (congrFun h (a, 0)) (b, 0)
end
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
structure aux_sym_7730 (y : aux_sym_3583 D.n ℝ) (U : aux_sym_5898 D.n) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
    (i S : Matrix ι ι ℚ) (J : Matrix ι ι ℝ) : Prop where
  aux_sym_1530 : D.AuxNs458 U y
  inj : Set.InjOn ρ U
  aux_sym_1028 : ∀ x ∈ U, (ρ x)ᵀ * S + S * ρ x = 0 ∧ i * ρ x = ρ x * i ∧ ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  im : i * i = -1 ∧ iᵀ * S + S * i = 0
  aux_sym_822 : J * J = -1 ∧ (-(aux_sym_7848 ℝ S * J)).PosDef ∧ ∀ x ∈ aux_sym_4713 U, J * aux_sym_6249 ρ ℝ x - aux_sym_6249 ρ ℝ x * J = (2 : ℝ) • aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x)
  un : ∀ m (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ → ∀ ε : ℤˣ, ∀ p : FreeAlgebra ℂ U, (1 + (ε • I) • aux_sym_7848 ℂ i) *
    FreeAlgebra.lift ℂ (fun x : U => aux_sym_7848 ℂ (ρ x)) p = 0 → FreeAlgebra.lift ℂ (fun x : U => σ (aux_sym_135 (aux_sym_8218 x))) p = 0
  mem : ∀ a ∈ aux_sym_4713 U, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U) → J ∈ Algebra.adjoin ℝ {aux_sym_6249 ρ ℝ a, aux_sym_7848 ℝ i}
theorem aux_sym_7730.aux_sym_3782 {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i S : Matrix ι ι ℚ}
    {J : Matrix ι ι ℝ} (h : aux_sym_7730 y U ρ i S J) {G : ℕ} (E : aux_sym_8165 S G) :
    ∃ τ, aux_sym_9078.aux_sym_822 τ = E.Ψ ℝ J ∧ aux_sym_3254 y U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) τ (E.Ψ ℚ i) := by
  obtain ⟨τ, t1, t2⟩ := aux_sym_283 (by rw [← map_mul, h.aux_sym_822.1, map_neg, map_one]) (E.pos J h.aux_sym_822.2.1)
  have x := eq_of_matrix_linear_map_lem ρ _ _ (E.map ℝ)
  refine ⟨τ, t2, ⟨h.aux_sym_1530, t1, fun a b c d e => h.inj b d (E.inj ℚ e), fun a b => ⟨E.sp _ (h.aux_sym_1028 a b).1, fun c d => ?_⟩,
    aux_sym_6249 _ ℝ, aux_eq_lem_6151 _ ℝ, fun a b => ?_⟩, ⟨?_, E.sp _ h.im.2, fun a b => ?_⟩, fun m σ s ε p z => h.un m σ s ε p (E.inj ℂ ?_),
    fun a b c => ?_⟩
  · change E.Ψ ℚ _ = E.Ψ ℚ _ * E.Ψ ℚ _ - E.Ψ ℚ _ * E.Ψ ℚ _
    rw [(h.aux_sym_1028 a b).2.2 c d, map_sub, map_mul, map_mul]
  · rw [x, x, t2, ← map_mul, ← map_mul, ← map_sub, h.aux_sym_822.2.2 a b, map_smul]
  · rw [← map_mul, h.im.1, map_neg, map_one]
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (h.aux_sym_1028 a b).2.1).trans (map_mul _ _ _))
  · rw [map_zero, map_mul, map_add, map_one, map_smul, ← aux_eq_lem_187, ← z]
    simp only [← E.map]; rfl
  · rw [t2, show aux_sym_3199.ext _ ℝ a = _ from x a, show aux_sym_9078.toR _ = _ from E.map ℝ i, ← Set.image_pair, ← AlgHom.map_adjoin]
    exact ⟨J, h.mem a b c, rfl⟩

theorem pre (w : auxDef_375) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) {𝔢 : aux_sym_5898 D.n} (h : AuxNs998 y U 𝔢) : ∃ m ≤ (D.n + 1) ^ D.n,
    ∃ ρ, ∃ i S S' : Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℚ, ∃ J, aux_sym_10136 S ∧ Sᵀ = -S ∧ S' * S = 1 ∧ aux_sym_7730 y U ρ i S J := by
  obtain ⟨-, t, -, -, m₀, σ₀, s₀, i₀⟩ := h
  obtain ⟨m, hm, ρ, v₀, s, c, u⟩ := aux_decl (fun _ => aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2) t
  have aux_sym_9412 : Set.InjOn (aux_sym_6249 ρ ℂ) (aux_sym_13 U) := fun x a z b e => i₀ a b (by
    obtain ⟨f, k⟩ := u _ σ₀ s₀
    rw [← k x a, ← k z b]; exact congrArg f (Subtype.ext e))
  have d := ((aux_sym_5655 D U y).2 t).2.1
  obtain ⟨H, p, hH⟩ := aux_sym_198 t.1 d s aux_sym_9412 w c
  have ce : ∀ a, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U) → ∀ x ∈ aux_sym_4713 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x := fun a b x e => by
    have := aux_iff_lem_1689.1 b x e
    rwa [aux_eq_lem_10312, neg_eq_zero, aux_sym_6328, sub_mulVec, sub_eq_zero, eq_comm] at this
  obtain ⟨a, a1, a0⟩ := (aux_sym_10256 D U y t.1).2.2.1
  obtain ⟨r, hr⟩ := aux_sym_194 t.1 d s aux_sym_9412 p hH a1 (ce a a0)
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := hr _ rfl
  obtain ⟨i, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := aux_sym_3228 (ι := Fin m)
  have aux_sym_3558 : ∀ (K : Type) [Field K] [CharZero K] (x : aux_sym_5046 m ℚ), aux_sym_7848 K (aux_decl_328 ℚ x) = aux_decl_328 K (aux_sym_7848 K x) := fun K _ _ =>
    eq_of_matrix_lem_166 _ _ Rat.cast_zero
  have aux_sym_9032 := eq_of_matrix_linear_map_lem ρ _ _ (aux_sym_3558 ℝ)
  have aux_sym_641 : aux_decl_328 ℝ (aux_sym_6249 ρ ℝ a * aeval (aux_sym_6249 ρ ℝ a * aux_sym_6249 ρ ℝ a) r) = aux_decl_328 ℝ (aux_sym_6249 ρ ℝ a) * aeval (aux_decl_328 ℝ (aux_sym_6249 ρ ℝ a) * aux_decl_328 ℝ (aux_sym_6249 ρ ℝ a)) r := by
    rw [map_mul, ← aeval_algHom_apply, map_mul]
  have aux_sym_7353 := fun x (k : x * aux_sym_6249 ρ ℝ a = aux_sym_6249 ρ ℝ a * x) => aeval_eq_of_poly_matrix_lem_4 k r
  generalize aux_sym_6249 ρ ℝ a * aeval (aux_sym_6249 ρ ℝ a * aux_sym_6249 ρ ℝ a) r = j at aux_sym_7167 aux_sym_4350 aux_sym_641 aux_sym_7353
  obtain ⟨J, aux_sym_5952⟩ : ∃ J, J = aux_decl_328 ℝ j + (1 + aux_decl_328 ℝ j * aux_decl_328 ℝ j) * aux_sym_7848 ℝ i := ⟨_, rfl⟩
  have sq : J * J = -1 := aux_sym_5952 ▸ aux_eq_lem_10139 (aux_sym_5959 ℝ j) (by simpa only [map_mul, map_neg] using congrArg (aux_decl_328 ℝ) aux_sym_7167)
    (by rw [← aux_eq_lem_11842, aux_sym_7635, ← aux_eq_lem_885 ℝ]; exact Matrix.map_neg _ Rat.cast_neg _)
  have b : ∀ x ∈ aux_sym_4713 U, J * aux_decl_328 ℝ (aux_sym_6249 ρ ℝ x) - aux_decl_328 ℝ (aux_sym_6249 ρ ℝ x) * J = (2 : ℝ) • aux_decl_328 ℝ (aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x)) ∧
      aux_decl_328 ℝ (aux_sym_6249 ρ ℝ (aux_sym_2332 D.L y *ᵥ x)) * J = J * aux_decl_328 ℝ (aux_sym_6249 ρ ℝ x) := fun x e => by
    have e1 := aux_sym_10238 t.1.2.2 x e
    have e2 := aux_sym_10238 t.1.2.2 _ e1
    have aux_sym_7858 := aux_eq_lem_12914 t.1.1 (x := ad D.L ℝ y *ᵥ x) ⟨x, rfl⟩
    obtain ⟨f1, f2⟩ := aux_sym_4350 _ ⟨e1, x, rfl⟩
    obtain ⟨aux_sym_2616, aux_sym_9157⟩ := aux_sym_4350 _ ⟨e2, _, rfl⟩
    rw [aux_sym_7858, map_neg] at aux_sym_2616 aux_sym_9157
    have aux_sym_3991 := aux_sym_7353 _ (eq_comm.1 (sub_eq_zero.1 (by
      rw [← aux_eq_lem_8464 s a1 (add_mem e e2), ce a a0 _ (add_mem e e2), mulVec_add, aux_sym_7858, add_neg_cancel, map_zero])))
    have := aux_eq_lem_11964 (j := aux_decl_328 ℝ j) (K := aux_decl_328 ℝ (aux_sym_6249 ρ ℝ (x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (Y := aux_decl_328 ℝ (aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ x)))
      (Z := aux_decl_328 ℝ (aux_sym_6249 ρ ℝ (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x))) (by rw [← map_mul, aux_sym_3991, map_mul]) (aux_sym_5959 ℝ _) (aux_sym_5959 ℝ _) (by rw [← map_mul, f1])
      (by rw [← map_mul, f2, map_neg]) (by rw [← map_mul, aux_sym_2616, map_neg]) (by rw [← map_mul, aux_sym_9157, neg_neg])
    rwa [← aux_sym_5952, ← map_sub, ← map_sub, add_sub_cancel_right, ← two_smul ℝ, ← map_add, ← map_add, add_assoc, ← two_smul ℝ,
      ← aux_eq_lem_1590] at this
  have h_step_27446 : (aux_sym_7848 ℝ i)ᵀ = -aux_sym_7848 ℝ i := (congrArg (aux_sym_7848 ℝ) aux_sym_4725).trans (Matrix.map_neg _ Rat.cast_neg _)
  have h_step_56065 : aux_sym_7848 ℝ i * J = J * aux_sym_7848 ℝ i := by
    have := aux_sym_5959 ℝ j
    rw [aux_sym_5952]; linear_combination (norm := noncomm_ring) this + (this * aux_decl_328 ℝ j + aux_decl_328 ℝ j * this) * aux_sym_7848 ℝ i
  obtain ⟨S, S', aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_5331 (insert i (aux_decl_328 ℚ '' (ρ '' U))) (of_matrix_lem_8 _ p) sq
    (aux_sym_5952 ▸ eq_zero_of_poly_matrix_lem_5 (by
      rw [eq_of_matrix_lem_689, ← map_mul, ← map_mul, hH a a1, aux_eq_lem_1590, ← ce a a0 a a1, aux_sym_6513, mulVec_zero, smul_zero, add_zero, map_neg,
        neg_add_cancel]) (by rw [h_step_27446, neg_mul, aux_sym_5959, neg_add_cancel]) (aux_sym_5959 ℝ _) r aux_sym_641)
    (by
      rintro _ (rfl | ⟨_, ⟨x, e, rfl⟩, rfl⟩)
      · rw [h_step_27446, neg_mul, ← mul_assoc, aux_sym_5959, mul_assoc, h_step_56065, mul_assoc, neg_add_cancel]
      · rw [aux_sym_3558, aux_sym_7848, ← aux_eq_lem_11698, ← mul_assoc, eq_of_matrix_lem_689, ← map_mul, hH _ (aux_sym_7515 e), map_neg, map_mul, neg_mul, mul_assoc,
          (b _ (aux_sym_7515 e)).2, mul_assoc, neg_add_cancel])
    fun S k => by
      have k' : ∀ g ∈ insert i (aux_decl_328 ℚ '' (ρ '' U)), (aux_sym_7848 ℝ g)ᵀ * aux_sym_7848 ℝ S + aux_sym_7848 ℝ S * aux_sym_7848 ℝ g = 0 := fun g e => by
        have := congrArg (Rat.castHom ℝ).mapMatrix (k g e)
        rwa [map_add, map_mul, map_mul, map_zero] at this
      refine aux_sym_5952 ▸ eq_zero_of_poly_matrix_lem_5 ?_ (k' i (.inl rfl)) (aux_sym_5959 ℝ _) r aux_sym_641
      rw [← aux_sym_9032]
      exact (aux_lem_31391 (W := LinearMap.ker ((LinearMap.mulRight ℝ (aux_sym_7848 ℝ S) ∘ₗ (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap +
        LinearMap.mulLeft ℝ (aux_sym_7848 ℝ S)) ∘ₗ aux_sym_6249 _ ℝ))).2 (fun x e => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, aux_eq_lem_11698]; exact k' _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩)) a1
  have aux_sym_2212 : Function.Injective (aux_sym_7848 (a := Fin m) (b := Fin m) ℝ) := Matrix.map_injective Rat.cast_injective
  refine ⟨m, hm, (aux_decl_328 ℚ).toLinearMap ∘ₗ ρ, i, S, S', J, aux_sym_7014, aux_sym_619, aux_sym_2634, t, fun x e z f o => ?_,
    fun x e => ⟨aux_sym_6603 _ (.inr ⟨_, ⟨x, e, rfl⟩, rfl⟩), aux_sym_5959 ℚ _, fun z f => ?_⟩, ⟨aux_sym_7635, aux_sym_6603 _ (.inl rfl)⟩,
    ⟨sq, h_step_14060, fun x e => by rw [aux_sym_9032, aux_sym_9032, (b x e).1]⟩, fun m' σ o ε q k => ?_, fun a' e f => ?_⟩
  · have := aux_sym_9412 (aux_sym_3800.2 (aux_sym_7515 e)) (aux_sym_3800.2 (aux_sym_7515 f)) (by rw [complex_eq_lem_441, complex_eq_lem_441, aux_eq_lem_6151, aux_eq_lem_6151, aux_injective_lem_225 _ (fun _ => 0) o])
    rw [complex_eq_lem_441, complex_eq_lem_441] at this
    exact funext fun l => Rat.cast_injective (congrFun this l)
  · change aux_decl_328 ℚ (ρ _) = aux_decl_328 ℚ (ρ x) * aux_decl_328 ℚ (ρ z) - aux_decl_328 ℚ (ρ z) * aux_decl_328 ℚ (ρ x)
    rw [← map_mul (aux_decl_328 ℚ), ← map_mul (aux_decl_328 ℚ), ← map_sub]
    have := aux_eq_lem_8464 s (aux_sym_7515 e) (aux_sym_7515 f)
    rw [aux_eq_lem_7051, aux_eq_lem_11698, aux_eq_lem_11698, aux_eq_lem_11698, ← aux_eq_lem_11842, ← aux_eq_lem_11842, ← Matrix.map_sub _ Rat.cast_sub] at this
    rw [aux_sym_2212 this]
  · obtain ⟨f, l⟩ := u _ σ o
    let g : U → Algebra.adjoin ℂ (aux_sym_6249 ρ ℂ '' aux_sym_13 U) := fun x => ⟨_, Algebra.subset_adjoin ⟨_, aux_sym_3800.2 (aux_sym_7515 x.2), rfl⟩⟩
    have : FreeAlgebra.lift ℂ g q = 0 := Subtype.ext (aux_sym_6145 (ε • I) _ (by
      rw [← k, ← Subalgebra.val_apply, ← aux_eq_lem_187, ← aux_eq_lem_187]
      congr 3; ext1 x
      exact ((aux_sym_3558 ℂ _).trans (congrArg _ ((congrArg _ (complex_eq_lem_441 _)).trans (aux_eq_lem_6151 ρ ℂ _)).symm)).symm))
    rw [← map_zero f, ← this, ← aux_eq_lem_187]
    simp only [g, l _ (aux_sym_3800.2 (aux_sym_7515 (Subtype.prop _)))]
  · obtain rfl : a' = a := sub_eq_zero.1 (aux_sym_3853 t.1 d (sub_mem e a1) fun x k _ _ => by
      rw [aux_eq_lem_8861, aux_eq_lem_10312, aux_sym_6328, sub_mulVec, ce a a0 x k, ce a' f x k]; simp)
    have h1 := Algebra.subset_adjoin (R := ℝ) (s := {aux_decl_328 ℝ (aux_sym_6249 ρ ℝ a'), aux_sym_7848 ℝ i}) (.inl rfl)
    have h2 := mul_mem h1 (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem h1 h1)) (aeval_mem_adjoin_singleton ℝ _ (p := r)))
    rw [aux_sym_9032, aux_sym_5952, aux_sym_641]
    exact add_mem h2 (mul_mem (add_mem (one_mem _) (mul_mem h2 h2)) (Algebra.subset_adjoin (.inr rfl)))

theorem aux_lem_29 (w : auxDef_375) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) : AuxNs2552 := fun D => ⟨4 * ((D.n + 1) ^ D.n * 2),
  fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, aux_sym_7014, aux_sym_619, aux_sym_2634, p⟩ := pre w a2 aux_sym_10256 aux_sym_5655 h
    obtain ⟨E, -⟩ := aux_sym_240 S S' aux_sym_7014 aux_sym_619 aux_sym_2634
    obtain ⟨τ, -, u⟩ := p.aux_sym_3782 E
    obtain ⟨r, c⟩ := aux_sym_2728 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩

end aux_sym_6671.aux_sym_4958
