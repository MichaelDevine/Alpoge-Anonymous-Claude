import Proofs.MvPolynomial.MvpolyMatrixFinrankEq6
import Proofs.MvPolynomial.MvpolyMatrixFinrank32
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix69

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
variable {D : AuxStruct54} (C : D.AuxNs171) {𝒰 : Ultrafilter ℕ} {y : ℕ → aux_sym_3583 D.n ℝ} {c₁ : Fin (C.r 3)}

theorem ne_zero_of_complex_eventually_lem_2 (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (hy : ∀ m, y m ∈ D.X) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {ξ : Fin (C.r 3) → ℂ}
    (h : AuxNs6773 aux_sym_4014 𝒰 (fun m => aux_sym_138 (C.θ 3) c₁ (y m)) ξ) : ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ aux_sym_138 (C.θ 3) c₁ p = ξ := by
  have B := (C.base 3 three_pos dvd_rfl).1.model
  have one : ξ c₁ = 1 := (aux_lem_14744 h c₁).2 (n.mono fun m a => div_self a)
  have ch : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ T, T ∈ C.𝒯 3 ∧ ∏ i ∈ T, C.θ 3 (y m) i ≠ 0 := .of_forall fun m => B.aux_sym_4076 _ (hy m)
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 ch
  have t : ∏ i ∈ T, ξ i ≠ 0 := (prod_lem_103 h T id).2 ((hT.and n).mono fun m a => Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 a.1.2 i hi) a.2)
  have aux_sym_3724 := dq _ _ D.X (C.θ 3) aux_sym_4014 aux_lem_22399 fun σ u p v => by
    obtain ⟨e1, e2⟩ := C.ex 3 σ three_pos dvd_rfl (u _ (AuxNs34.aux_mem_lem_1129 C three_pos dvd_rfl))
    obtain ⟨p', w, a, b⟩ := e1 p v
    exact ⟨p', e2 _ _ _ a b⟩
  obtain ⟨p, a, s, -, e⟩ := B.image ξ (fun z => one_ne_zero (one.symm.trans (congrFun z c₁))) ⟨T, hT.exists.elim fun _ a => a.1, t⟩
    fun k P hP v => by
      refine (Submodule.span_le (p := (RingHom.ker (eval ξ)).restrictScalars ℂ)).2 ?_ (aux_sym_3724 k P hP v)
      rintro Q ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩
      refine (h Q aux_sym_1492).2 (.of_forall fun m => ?_)
      show eval (aux_sym_138 (C.θ 3) c₁ (y m)) Q = 0
      rw [AuxNs34.aux_eq_lem_8349, AuxNs34.aux_eq_lem_10476 aux_sym_1323, aux_sym_4257 _ (hy m), mul_zero]
  have e1 : s * C.θ 3 p c₁ = 1 := (congrFun e c₁).symm.trans one
  exact ⟨p, a, right_ne_zero_of_mul_eq_one e1, by rw [AuxNs34.aux_eq_lem_8349, e, eq_inv_of_mul_eq_one_left e1]⟩

theorem aux_decl_786 {M a : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ} (aux_sym_2105 : 𝒜 0 = 1) (c₀ : Fin (C.r M)) (x : aux_sym_3583 D.n ℝ) (i : Fin (C.r 3)) :
    aux_sym_36 C M 𝒜 c₀ x (.inr (0, c₁, i)) = aux_sym_138 (C.θ 3) c₁ x i := by
  show aux_sym_138 (C.θ 3) c₁ (aux_sym_4062 (𝒜 0) *ᵥ x) i = _
  rw [aux_sym_2105, L.aux_eq_lem_4667, one_mulVec]

theorem lift (lim : aux_sym_2832.AuxNs5132) (aux_sym_5807 : AuxNs4880) (n : ∀ᶠ m in (𝒰 : Filter ℕ), C.θ 3 (y m) c₁ ≠ 0) {p : aux_sym_3583 D.n ℝ} (hp : p ∈ D.X)
    (p1 : C.θ 3 p c₁ ≠ 0) (h : AuxNs6773 aux_sym_4014 𝒰 (fun m => aux_sym_138 (C.θ 3) c₁ (y m)) (aux_sym_138 (C.θ 3) c₁ p)) {M a : ℕ} {𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ}
    (aux_sym_2105 : 𝒜 0 = 1) (lv : AuxNs5727 M 𝒜) {c₀ : Fin (C.r M)} (p0 : C.θ M p c₀ ≠ 0) : ∃ x : ℕ → aux_sym_3583 D.n ℝ,
      AuxNs6773 aux_sym_4014 𝒰 (fun m => aux_sym_36 C M 𝒜 c₀ (x m)) (aux_sym_36 C M 𝒜 c₀ p) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), x m ∈ D.X ∧
        aux_sym_138 (C.θ 3) c₁ (x m) = aux_sym_138 (C.θ 3) c₁ (y m) ∧ aux_sym_9078.aux_sym_5591 (C.θ 3 (y m)) (C.θ 3 (x m)) := by
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_5807 D C M _ 𝒜 c₀ lv p hp p0
  obtain ⟨z, hz⟩ := ((lim _ aux_sym_4014 𝒰 _ aux_lem_22399).2 _ h).2 _ (aux_sym_36 C M 𝒜 c₀ p) fun j =>
    aux_lem_1026 (fun t ht => (le_sup_right : _ ≤ aux_sym_4014 ⊔ _) (Subfield.subset_closure ht)) (aux_sym_1247 c₁ j p1)
  have h2 : AuxNs6773 aux_sym_4014 𝒰 z (aux_sym_36 C M 𝒜 c₀ p) := aux_lem_8187 hz .inr
  obtain ⟨q, aux_sym_1323, -⟩ := lv.2.1
  obtain ⟨T, T1, aux_sym_1183⟩ := (C.base M lv.1 ((dvd_mul_right 3 _).trans aux_sym_1323)).1.model.aux_sym_4076 p hp
  have e1 := (prod_lem_103 h2 T .inl).1 (Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_1183 i hi) p0)
  have e2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, z m (.inr (0, c₁, i)) = aux_sym_138 (C.θ 3) c₁ (y m) i := eventually_all.2 fun i =>
    (aux_lem_31898 hz (.inr (.inr (0, c₁, i))) (.inl i)).1 (aux_decl_786 C aux_sym_2105 c₀ p i)
  have aux_sym_7858 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, x ∈ D.X ∧ C.θ M x c₀ ≠ 0 ∧ aux_sym_36 C M 𝒜 c₀ x = z m := by
    filter_upwards [((lim _ aux_sym_4014 𝒰 _ aux_lem_22399).2 _ h2).1, e1] with m aux_sym_8407 aux_sym_6691
    exact l1 _ (mvpoly_aeval_iff_lem_12.2 fun Q e => (aux_lem_7174 _ Q).symm.trans (aux_sym_8407 _ (aux_sym_2832.aux_sym_10200.aux_iff_lem_10.2 ⟨Q, rfl⟩) ((aux_lem_7174 _ Q).trans e))) ⟨T, T1, aux_sym_6691⟩
  obtain ⟨x, hx⟩ := aux_sym_7858.choice
  refine ⟨x, of_eventually_filter_lem_10 h2 (hx.mono fun m b => b.2.2.symm), ?_⟩
  filter_upwards [hx, e2, n] with m aux_sym_8407 aux_sym_6691 aux_sym_5404
  have r : ∀ i, C.θ 3 (x m) i / C.θ 3 (x m) c₁ = C.θ 3 (y m) i / C.θ 3 (y m) c₁ := fun i =>
    (aux_decl_786 C aux_sym_2105 c₀ (x m) i).symm.trans ((congrFun aux_sym_8407.2.2 _).trans (aux_sym_6691 i))
  have n' : C.θ 3 (x m) c₁ ≠ 0 := fun z => div_ne_zero aux_sym_5404 aux_sym_5404 ((r c₁).symm.trans (by rw [z, zero_div]))
  exact ⟨aux_sym_8407.1, funext r, C.θ 3 (x m) c₁ / C.θ 3 (y m) c₁, div_ne_zero n' aux_sym_5404, funext fun i =>
    ((div_eq_iff n').1 (r i)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩

end aux_sym_6671.Z.aux_sym_1601
