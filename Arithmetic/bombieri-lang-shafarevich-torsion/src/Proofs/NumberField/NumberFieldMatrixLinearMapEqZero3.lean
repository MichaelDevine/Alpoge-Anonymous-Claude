import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Matrix.MatrixLinearMapAlgHomEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix

theorem AuxNs6420.aux_sym_378 (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) {K : aux_decl_563} [NumberField K] {A : aux_sym_5167.aux_sym_6953.AuxNs6036 K} {m : ℕ} {c : AuxNs43 A m} (s : AuxNs2662 c) (f : aux_decl_845 A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : aux_sym_8736 A.dim A.dim, matrixComplexDef_58 s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.aux_sym_1319
  obtain ⟨add, -, -, N, hN⟩ := aux_sym_951 K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (aux_sym_5201 s.X.Ω (aux_sym_152 b), s.π b) ∈ s.u := fun b => (s.emb.aux_sym_8744.2 _ _).2 (s.aux_sym_5420 b).symm
  obtain ⟨n, n0, hn⟩ := s.un.aux_sym_8675.ker.2
  obtain ⟨a, ha⟩ := AuxNs6420.aux_sym_138 s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact AuxNs6420.aux_decl_292 (s.emb.tr.ker.1 ((s.emb.aux_sym_8744.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem AuxNs6420.aux_sym_4519 {g : ℕ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {φ : Fin 8 → aux_sym_8736 (8 * g) g} (h : aux_sym_5167.aux_sym_6953.Dual.matrixLinearMapSumDef_3 L φ) {b : aux_sym_9092 (Fin (8 * g))} {a : aux_sym_9092 (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → aux_sym_9092 (Fin g)) q) (m : b ∈ AuxStruct291 _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => aux_sym_9092 (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem AuxNs6420.aux_sym_216 {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : aux_sym_4990 Ω) (o' : aux_sym_4990 W) {φ : Fin 8 → aux_sym_8736 h g} {l : ℕ}
    (iso : AuxNs199 W Ω φ l) (on : ∀ x : Fin 8 → aux_sym_9092 (Fin g), ∃ a, ∀ i, φ i a = x i) {π : aux_sym_9092 (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ AuxStruct291 (Fin h))
    (up : ∀ a ∈ AuxStruct291 (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → aux_sym_8736 g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → aux_sym_9092 (Fin g)) k) ∧
      (∀ i, (matrixComplexDef_58 Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ AuxStruct291 (Fin h)) ∧ AuxNs1704 Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, AuxNs1704 W W C y → AuxNs1704 Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : aux_sym_8736 g g), matrixComplexDef_58 Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : aux_sym_8736 h h, matrixComplexDef_58 W W y ∧ (∀ b ∈ AuxStruct291 (Fin h), y b ∈ AuxStruct291 (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, aux_sym_10448, li⟩ := AuxNs6420.aux_decl_130 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ AuxStruct291 (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, aux_sym_10448, fun C y => AuxNs6420.aux_sym_8430 o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), AuxNs6420.of_linear_map_lem_12 o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := AuxNs6420.aux_sym_8430 o o' (li i).1 (li i).2 (AuxNs6420.aux_sym_62 o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem aux_sym_7358 (aux_sym_951 : aux_sym_3085.matrixComplexDef_176) : aux_sym_3085.auxDef_12607 := by
  intro K _ A m c s
  have := s.aux_sym_1319
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := AuxNs6420.aux_sym_216 s.emb.tr.sg s.un.sg s.un.iso s.un.aux_sym_1139 s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (AuxNs6420.aux_sym_4519 s.aux_sym_4519 (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := AuxNs6420.aux_sym_378 aux_sym_951 s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end aux_sym_3085.P
