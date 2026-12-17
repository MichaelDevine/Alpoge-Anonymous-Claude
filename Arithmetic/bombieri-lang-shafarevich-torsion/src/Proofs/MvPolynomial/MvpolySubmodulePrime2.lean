import Proofs.WittVector.WittMvpolyMatrix4

noncomputable section
namespace aux_sym_5167.AuxNs1036.AuxNs5440
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs1036

variable {p : ℕ} [Fact p.Prime]

def auxDef_5219 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : aux_sym_384 fun _ : κ' => n) : aux_sym_384 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem aux_eq_lem_12973 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : aux_sym_87 fun _ : κ' => n) :
    aux_sym_377 p (1 : κ → ℝ) (Finsupp.mapDomain (auxDef_5219 n f) a) = aux_sym_377 p 1 a := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : aux_sym_384 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * aux_sym_3308 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem aux_mem_lem_1961 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : AuxStruct4 R fun _ : κ' => n} (hP : P ∈ submoduleDef_45 p (fun _ : κ' => n) R 1 γ) :
    rename (auxDef_5219 n f) P ∈ submoduleDef_45 p (fun _ : κ => n) R 1 γ' := by
  rw [aux_sym_6919] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [aux_eq_lem_12973]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem aux_mem_lem_1543 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : AuxStruct4 R fun _ : κ' => n}
    (hP : P ∈ submoduleDef_52 p (fun _ : κ' => n) R 1 γ) : rename (auxDef_5219 n f) P ∈ submoduleDef_52 p (fun _ : κ => n) R 1 γ := by
  rw [aux_iff_lem_1923] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [aux_eq_lem_12973]
  exact hP u (mem_support_iff.2 hu)

end AuxNs5440

open MvPolynomial

theorem aux_lem_19230 : AuxNs5440 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (AuxNs5440.auxDef_5219 n e) P,
    ⟨AuxNs5440.aux_mem_lem_1543 e hP.1, AuxNs5440.aux_mem_lem_1961 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end aux_sym_5167.AuxNs1036
