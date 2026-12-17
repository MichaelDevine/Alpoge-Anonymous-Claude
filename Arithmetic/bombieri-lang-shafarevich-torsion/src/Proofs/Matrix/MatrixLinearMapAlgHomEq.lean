import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs6420
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem eq_of_linear_map_lem_32 {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (aux_sym_152 a) = f' (aux_sym_152 a)) : f = f' :=
  LinearMap.ext (aux_lem_4100 (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem eq_of_linear_map_lem_57 {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : aux_sym_9092 (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ AuxStruct291 (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ AuxStruct291 (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def aux_sym_8406 (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem aux_sym_62 (hW : aux_sym_4990 W) : AuxNs1704 W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem aux_sym_8430 (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) {ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)} (l : matrixComplexDef_58 Ω W ψ) (i : ∀ a b, aux_sym_4960 (ψ a) (ψ b) = aux_sym_4960 a b) {C : ℕ} {y : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h)}
    (s : AuxNs1704 W W C y) : AuxNs1704 Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 h_step_54887
  obtain ⟨P', J', j', t'⟩ := aux_sym_1873 hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := linear_map_eq_lem_12 ψ
  have e1 : ∀ x, aux_sym_5201 W (ψ' x) = N *ᵥ aux_sym_5201 Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (eq_of_linear_map_lem_32 (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (aux_sym_152 a)) = N *ᵥ P (aux_sym_152 a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (eq_of_linear_map_lem_32 (f := (aux_sym_8406 h).compl₁₂ ψ' ψ') (f' := aux_sym_8406 g) fun a => eq_of_linear_map_lem_32 fun b =>
    show sym (ψ' (aux_sym_152 a)) (ψ' (aux_sym_152 b)) = sym (aux_sym_152 a) (aux_sym_152 b) by rw [e, e, aux_eq_lem_2617, aux_eq_lem_2617, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem aux_decl_130 {ι : Type} [Fintype ι] [DecidableEq ι] (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) {φ : ι → aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)} {l : ℕ} (iso : AuxNs199 W Ω φ l) (on : ∀ x : ι → aux_sym_9092 (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → aux_sym_9092 (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, matrixComplexDef_58 Ω W (ψ i) ∧ ∀ a b, aux_sym_4960 (ψ i a) (ψ i b) = aux_sym_4960 a b := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 h_step_54887
  obtain ⟨P', J', j', t'⟩ := aux_sym_1873 hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, aux_sym_4960 a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [aux_sym_4960])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [aux_sym_4960] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [aux_sym_4960] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : aux_sym_9092 (Fin h) ≃ₗ[ℚ] (ι → aux_sym_9092 (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => aux_sym_9092 (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → aux_sym_9092 (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.aux_sym_378 t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.aux_sym_378 t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [aux_sym_4960]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem of_linear_map_lem_12 {ψ : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)} {a : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)} {φ : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin g)} (h_step_54887 : aux_sym_4990 Ω) (hW : aux_sym_4990 W) (l : ℕ)
    (p : matrixComplexDef_58 Ω W ψ) (q : matrixComplexDef_58 Ω Ω a) (r : matrixComplexDef_58 W Ω φ) : matrixComplexDef_58 W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 h_step_54887
  obtain ⟨P', J', j', t'⟩ := aux_sym_1873 hW
  refine (t'.aux_sym_378 t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.aux_sym_378 t).1 r, (t.aux_sym_378 t).1 q, (t.aux_sym_378 t').1 p]
theorem aux_sym_138 (h_step_54887 : aux_sym_4990 Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ AuxStruct291 (Fin g), ∀ x, aux_sym_5201 Ω x = N *ᵥ aux_sym_5201 Ω (aux_sym_152 (m • b)) → ∃ c, x = aux_sym_152 c) :
    ∃ a : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), ∀ b, aux_sym_5201 Ω (aux_sym_152 (a b)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 b) := by
  obtain ⟨P, J, j, t⟩ := aux_sym_1873 h_step_54887
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : aux_sym_9092 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, aux_sym_5201 Ω (T b) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ linearMapDef_117, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : linearMapDef_117 ∘ₗ linearMapDef_76 r ∘ₗ T = T := eq_of_linear_map_lem_57 m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := eq_of_linear_map_lem_86 r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨linearMapDef_76 r ∘ₗ T, fun b => (congrArg (aux_sym_5201 Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem aux_decl_292 {x : V (Fin g)} (m : x ∈ aux_sym_5109 g) : ∃ c, x = aux_sym_152 c := by
  have : aux_sym_5109 g ≤ (linearMapDef_117 (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end aux_sym_3085.P.AuxNs6420
