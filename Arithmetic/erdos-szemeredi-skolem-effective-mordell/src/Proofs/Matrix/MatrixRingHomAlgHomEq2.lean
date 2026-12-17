module
public import Proofs.General.AuxLemmas259

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual

namespace AuxNs6112

variable {E F : Type} [Field E] [Field F] [Algebra aux_sym_7787 E] [Algebra aux_sym_7787 F] {g : ℕ}

theorem aux_lem_3844 (b φ : F) (x : Fin g → F) : aux_sym_198 aux_sym_7787 (b * φ) x = b • aux_sym_198 aux_sym_7787 φ x := by
  simp [aux_sym_198, mul_smul]

theorem aux_lem_17585 {ι : Type} (s : Finset ι) (φ : ι → F) (x : Fin g → F) :
    aux_sym_198 aux_sym_7787 (∑ k ∈ s, φ k) x = ∑ k ∈ s, aux_sym_198 aux_sym_7787 (φ k) x := by
  simp [aux_sym_198, Finset.sum_smul]

theorem sum_eq_of_alg_hom_lem_2 (h : AuxNs2730) (i : E →ₐ[aux_sym_7787] F) {n : ℕ} (φ : E) (x : Fin g → E) (a : Fin n → E)
    (f : Fin n → Fin g → E) (e : aux_sym_198 aux_sym_7787 φ x = ∑ j, aux_sym_198 aux_sym_7787 (a j) (f j)) :
    aux_sym_198 aux_sym_7787 (i φ) (i ∘ x) = ∑ j, aux_sym_198 aux_sym_7787 (i (a j)) (i ∘ f j) := by
  have := (h aux_sym_7787 E aux_sym_7787 F (RingHom.id _) (i : E →+* F) g (n + 1) (Fin.cons φ fun j => -a j) (Fin.cons x f)
    (RingHom.ext i.commutes)).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e, ← Finset.sum_add_distrib]
      simp [aux_sym_198, neg_smul])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa [aux_sym_198, neg_smul] using this

theorem map (h : AuxNs2730) (i : E →ₐ[aux_sym_7787] F) {φ : E} {x : Fin g → E} {φ' : F} {x' : Fin g → F} {c : aux_sym_7787}
    (hc : AuxNs769 φ x) (e : aux_sym_198 aux_sym_7787 φ' x' = aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F c * i φ) (i ∘ x)) :
    AuxNs769 φ' x' := by
  classical
  obtain ⟨c₀, 𝒮, hc₀, hO, hS⟩ := hc
  by_cases hc0 : c = 0
  · refine ⟨1, {∅}, one_ne_zero, fun O => ⟨∅, Finset.mem_singleton_self _, by simp⟩,
      fun S _ => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩⟩
    rw [aux_lem_3844, e, hc0]
    simp [aux_sym_198]
  · refine ⟨c₀ * c⁻¹, 𝒮.image (Finset.image i), mul_ne_zero hc₀ (inv_ne_zero hc0), fun O => ?_, ?_⟩
    · obtain ⟨S, h_step_45844, h_step_45050⟩ := hO (O.comap (i : E →+* F))
      refine ⟨S.image i, Finset.mem_image_of_mem _ h_step_45844, fun z hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_step_45050 w hw)
    · intro S' hS'
      obtain ⟨S, h_step_45844, rfl⟩ := Finset.mem_image.1 hS'
      obtain ⟨n, a, f, hmem, hf⟩ := hS S h_step_45844
      refine ⟨n, fun j => i (a j), fun j => i ∘ f j, fun j => ⟨?_, fun k => ?_⟩, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 (hmem j).1))
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ((hmem j).2 k)))
      · have key := sum_eq_of_alg_hom_lem_2 h i _ x a f hf
        have : aux_sym_198 aux_sym_7787 (algebraMap aux_sym_7787 F (c₀ * c⁻¹) * φ') x' = aux_sym_198 aux_sym_7787 (i (algebraMap aux_sym_7787 E c₀ * φ)) (i ∘ x) := by
          rw [aux_lem_3844, e, ← aux_lem_3844]
          congr 1
          simp only [map_mul, AlgHom.commutes]
          rw [← mul_assoc, mul_assoc (algebraMap aux_sym_7787 F c₀), ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
        rw [this, key]
        rfl

theorem sum_prod_of_alg_hom_lem (hB : AuxNs1400) (hP : AuxNs590) {J : Type} [Fintype J] [DecidableEq J] {E : J → Type}
    [∀ j, Field (E j)] [∀ j, Algebra aux_sym_7787 (E j)] (i : ∀ j, E j →ₐ[aux_sym_7787] F) {G : ℕ}
    (e : Fin G ≃ J × Fin g) (x : ∀ j, Fin g → E j) (hx : ∀ j, AuxNs146 aux_sym_7787 (x j)) (b : ∀ j, E j) (n : J → ℕ)
    (a : ∀ j, Fin (n j) → E j) (f : ∀ j, Fin (n j) → Fin g → E j)
    (hb : ∀ j, aux_sym_198 aux_sym_7787 (b j) (x j) = ∑ k, aux_sym_198 aux_sym_7787 (a j k) (f j k)) :
    aux_sym_198 aux_sym_7787 (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2)) =
      ∑ κ : (∀ j, Fin (n j)), aux_sym_198 aux_sym_7787 (∏ j, i j (a j (κ j))) fun m => i _ (f (e m).1 (κ (e m).1) (e m).2) := by
  classical
  have key : ∀ j k, ∃ β : E j, aux_sym_198 aux_sym_7787 β (x j) = aux_sym_198 aux_sym_7787 (a j k) (f j k) := by
    intro j k
    obtain ⟨-, -, D, hD⟩ := (hB aux_sym_7787 (E j) g (x j)).2.2 (hx j)
    exact ⟨_, ((hB aux_sym_7787 (E j) g (x j)).1 (a j k) (f j k) (Matrix.of fun r l => D l (f j k r)) fun r => hD _).symm⟩
  choose β hβ using key
  have hsum : ∀ j, b j = ∑ k, β j k := by
    intro j
    refine (((hB aux_sym_7787 (E j) g (x j)).2.2 (hx j)).1 (aux_sym_198 aux_sym_7787 (b j) (x j))).unique rfl ?_
    rw [hb j, aux_lem_17585]
    exact Finset.sum_congr rfl fun k _ => (hβ j k).symm
  calc aux_sym_198 aux_sym_7787 (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2))
      = aux_sym_198 aux_sym_7787 (∏ j, ∑ k, i j (β j k)) (fun m => i _ (x (e m).1 (e m).2)) := by
        simp_rw [hsum, map_sum]
    _ = aux_sym_198 aux_sym_7787 (∑ κ : (∀ j, Fin (n j)), ∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ κ : (∀ j, Fin (n j)), aux_sym_198 aux_sym_7787 (∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) :=
        aux_lem_17585 _ _ _
    _ = _ := Finset.sum_congr rfl fun κ _ =>
        hP J E F i g G e (fun j => β j (κ j)) (fun j => a j (κ j)) x (fun j => f j (κ j)) hx fun j => hβ j (κ j)

theorem aux_decl_100 (hB : AuxNs1400) (hP : AuxNs590) :
    intermediateFieldAlgHomIUnionDef fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, AuxNs769 (φ j) (x j)) → AuxNs769 ψ y := by
  classical
  intro J _ E _ _ F _ _ i g G e φ x _ _ hx _ hc
  choose c 𝒮 hc0 hO hS using hc
  choose n a f hmem hf using hS
  let A : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → F :=
    fun s κ => ∏ j, i j (a j (s j).1 (s j).2 (κ j))
  let B : ∀ s : (∀ j, {S // S ∈ 𝒮 j}), (∀ j, Fin (n j (s j).1 (s j).2)) → Fin G → F :=
    fun s κ m => i (e m).1 (f (e m).1 (s (e m).1).1 (s (e m).1).2 (κ (e m).1) (e m).2)
  let T : (∀ j, {S // S ∈ 𝒮 j}) → Finset F :=
    fun s => Finset.univ.image (A s) ∪ Finset.univ.biUnion fun κ => Finset.univ.image (B s κ)
  have hA : ∀ s κ, A s κ ∈ T s := fun s κ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ κ))
  have hB' : ∀ s κ m, B s κ m ∈ T s := fun s κ m =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ κ, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩)
  refine ⟨∏ j, c j, Finset.univ.image T, Finset.prod_ne_zero_iff.2 fun j _ => hc0 j, fun O => ?_, ?_⟩
  · have h_step_27837 := fun j => hO j (O.comap (i j : E j →+* F))
    choose S h_step_45844 h_step_45050 using h_step_27837
    refine ⟨T fun j => ⟨S j, h_step_45844 j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z hz => ?_⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hz
      exact prod_mem fun j _ => ValuationSubring.mem_comap.1 (h_step_45050 j _ (Finset.mem_coe.1 (hmem j _ _ (κ j)).1))
    · obtain ⟨κ, -, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_step_45050 _ _ (Finset.mem_coe.1 ((hmem _ _ _ _).2 _)))
  · intro S' hS'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hS'
    let eq := Fintype.equivFin (∀ j, Fin (n j (s j).1 (s j).2))
    refine ⟨Fintype.card (∀ j, Fin (n j (s j).1 (s j).2)), fun t => A s (eq.symm t), fun t => B s (eq.symm t),
      fun t => ⟨Finset.mem_coe.2 (hA _ _), fun m => Finset.mem_coe.2 (hB' _ _ _)⟩, ?_⟩
    have h1 : algebraMap aux_sym_7787 F (∏ j, c j) * ∏ j, i j (φ j) = ∏ j, i j (algebraMap aux_sym_7787 (E j) (c j) * φ j) := by
      simp only [map_prod, map_mul, AlgHom.commutes, Finset.prod_mul_distrib]
    rw [h1, sum_prod_of_alg_hom_lem hB hP i e x hx _ (fun j => n j (s j).1 (s j).2) (fun j => a j (s j).1 (s j).2)
      (fun j => f j (s j).1 (s j).2) fun j => hf j _ _]
    exact (eq.symm.sum_comp fun κ => aux_sym_198 aux_sym_7787 (A s κ) (B s κ)).symm

end AuxNs6112

public theorem aux_lem_14388 : auxDef_1538 := fun hB hM hP =>
  ⟨fun _ _ _ _ _ _ i _ _ _ _ _ _ hc e => AuxNs6112.map hM i hc e, AuxNs6112.aux_decl_100 hB hP⟩

end aux_sym_5167.aux_sym_6953.Dual
