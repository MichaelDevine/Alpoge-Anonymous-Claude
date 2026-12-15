module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual

namespace CoreArithmeticNs3562

variable {E F : Type} [Field E] [Field F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 F] {g : ℕ}

theorem artin_galois_eq_lem_1156 (b φ : F) (x : Fin g → F) : sum_eq_lem_32 ArtinGaloisStruct462 (b * φ) x = b • sum_eq_lem_32 ArtinGaloisStruct462 φ x := by
  simp [sum_eq_lem_32, mul_smul]

theorem sum_mem_lem_1086 {ι : Type} (s : Finset ι) (φ : ι → F) (x : Fin g → F) :
    sum_eq_lem_32 ArtinGaloisStruct462 (∑ k ∈ s, φ k) x = ∑ k ∈ s, sum_eq_lem_32 ArtinGaloisStruct462 (φ k) x := by
  simp [sum_eq_lem_32, Finset.sum_smul]

theorem sum_eq_lem_254 (h : SchemesCurvesNs386) (i : E →ₐ[ArtinGaloisStruct462] F) {n : ℕ} (φ : E) (x : Fin g → E) (a : Fin n → E)
    (f : Fin n → Fin g → E) (e : sum_eq_lem_32 ArtinGaloisStruct462 φ x = ∑ j, sum_eq_lem_32 ArtinGaloisStruct462 (a j) (f j)) :
    sum_eq_lem_32 ArtinGaloisStruct462 (i φ) (i ∘ x) = ∑ j, sum_eq_lem_32 ArtinGaloisStruct462 (i (a j)) (i ∘ f j) := by
  have := (h ArtinGaloisStruct462 E ArtinGaloisStruct462 F (RingHom.id _) (i : E →+* F) g (n + 1) (Fin.cons φ fun j => -a j) (Fin.cons x f)
    (RingHom.ext i.commutes)).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [e, ← Finset.sum_add_distrib]
      simp [sum_eq_lem_32, neg_smul])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ] at this
  rw [← sub_eq_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa [sum_eq_lem_32, neg_smul] using this

theorem map (h : SchemesCurvesNs386) (i : E →ₐ[ArtinGaloisStruct462] F) {φ : E} {x : Fin g → E} {φ' : F} {x' : Fin g → F} {c : ArtinGaloisStruct462}
    (hc : CombinatoricsGraphNs90 φ x) (e : sum_eq_lem_32 ArtinGaloisStruct462 φ' x' = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F c * i φ) (i ∘ x)) :
    CombinatoricsGraphNs90 φ' x' := by
  classical
  obtain ⟨c₀, 𝒮, hc₀, hO, hS⟩ := hc
  by_cases hc0 : c = 0
  · refine ⟨1, {∅}, one_ne_zero, fun O => ⟨∅, Finset.mem_singleton_self _, by simp⟩,
      fun S _ => ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩⟩
    rw [artin_galois_eq_lem_1156, e, hc0]
    simp [sum_eq_lem_32]
  · refine ⟨c₀ * c⁻¹, 𝒮.image (Finset.image i), mul_ne_zero hc₀ (inv_ne_zero hc0), fun O => ?_, ?_⟩
    · obtain ⟨S, h_step_hyp_51780, h_mem_hyp_3486⟩ := hO (O.comap (i : E →+* F))
      refine ⟨S.image i, Finset.mem_image_of_mem _ h_step_hyp_51780, fun z hz => ?_⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_mem_hyp_3486 w hw)
    · intro S' hS'
      obtain ⟨S, h_step_hyp_51780, rfl⟩ := Finset.mem_image.1 hS'
      obtain ⟨n, a, f, hmem, hf⟩ := hS S h_step_hyp_51780
      refine ⟨n, fun j => i (a j), fun j => i ∘ f j, fun j => ⟨?_, fun k => ?_⟩, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 (hmem j).1))
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ((hmem j).2 k)))
      · have key := sum_eq_lem_254 h i _ x a f hf
        have : sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 F (c₀ * c⁻¹) * φ') x' = sum_eq_lem_32 ArtinGaloisStruct462 (i (algebraMap ArtinGaloisStruct462 E c₀ * φ)) (i ∘ x) := by
          rw [artin_galois_eq_lem_1156, e, ← artin_galois_eq_lem_1156]
          congr 1
          simp only [map_mul, AlgHom.commutes]
          rw [← mul_assoc, mul_assoc (algebraMap ArtinGaloisStruct462 F c₀), ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
        rw [this, key]
        rfl

theorem prod_eq_of_sum_lem_42 (hB : MatrixLinearRelationsNs) (hP : SchemesCurvesNs56) {J : Type} [Fintype J] [DecidableEq J] {E : J → Type}
    [∀ j, Field (E j)] [∀ j, Algebra ArtinGaloisStruct462 (E j)] (i : ∀ j, E j →ₐ[ArtinGaloisStruct462] F) {G : ℕ}
    (e : Fin G ≃ J × Fin g) (x : ∀ j, Fin g → E j) (hx : ∀ j, LinearRecurrenceNs4 ArtinGaloisStruct462 (x j)) (b : ∀ j, E j) (n : J → ℕ)
    (a : ∀ j, Fin (n j) → E j) (f : ∀ j, Fin (n j) → Fin g → E j)
    (hb : ∀ j, sum_eq_lem_32 ArtinGaloisStruct462 (b j) (x j) = ∑ k, sum_eq_lem_32 ArtinGaloisStruct462 (a j k) (f j k)) :
    sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2)) =
      ∑ κ : (∀ j, Fin (n j)), sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (a j (κ j))) fun m => i _ (f (e m).1 (κ (e m).1) (e m).2) := by
  classical
  have key : ∀ j k, ∃ β : E j, sum_eq_lem_32 ArtinGaloisStruct462 β (x j) = sum_eq_lem_32 ArtinGaloisStruct462 (a j k) (f j k) := by
    intro j k
    obtain ⟨-, -, D, hD⟩ := (hB ArtinGaloisStruct462 (E j) g (x j)).2.2 (hx j)
    exact ⟨_, ((hB ArtinGaloisStruct462 (E j) g (x j)).1 (a j k) (f j k) (Matrix.of fun r l => D l (f j k r)) fun r => hD _).symm⟩
  choose β hβ using key
  have hsum : ∀ j, b j = ∑ k, β j k := by
    intro j
    refine (((hB ArtinGaloisStruct462 (E j) g (x j)).2.2 (hx j)).1 (sum_eq_lem_32 ArtinGaloisStruct462 (b j) (x j))).unique rfl ?_
    rw [hb j, sum_mem_lem_1086]
    exact Finset.sum_congr rfl fun k _ => (hβ j k).symm
  calc sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (b j)) (fun m => i _ (x (e m).1 (e m).2))
      = sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, ∑ k, i j (β j k)) (fun m => i _ (x (e m).1 (e m).2)) := by
        simp_rw [hsum, map_sum]
    _ = sum_eq_lem_32 ArtinGaloisStruct462 (∑ κ : (∀ j, Fin (n j)), ∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ κ : (∀ j, Fin (n j)), sum_eq_lem_32 ArtinGaloisStruct462 (∏ j, i j (β j (κ j))) (fun m => i _ (x (e m).1 (e m).2)) :=
        sum_mem_lem_1086 _ _ _
    _ = _ := Finset.sum_congr rfl fun κ _ =>
        hP J E F i g G e (fun j => β j (κ j)) (fun j => a j (κ j)) x (fun j => f j (κ j)) hx fun j => hβ j (κ j)

theorem sum_prod_mem_of_mvpoly_poly_lem (hB : MatrixLinearRelationsNs) (hP : SchemesCurvesNs56) :
    IsArtinGaloisPropPred22 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, CombinatoricsGraphNs90 (φ j) (x j)) → CombinatoricsGraphNs90 ψ y := by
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
  · have h_eq_hyp_4800 := fun j => hO j (O.comap (i j : E j →+* F))
    choose S h_step_hyp_51780 h_mem_hyp_3486 using h_eq_hyp_4800
    refine ⟨T fun j => ⟨S j, h_step_hyp_51780 j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z hz => ?_⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hz
      exact prod_mem fun j _ => ValuationSubring.mem_comap.1 (h_mem_hyp_3486 j _ (Finset.mem_coe.1 (hmem j _ _ (κ j)).1))
    · obtain ⟨κ, -, hz⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz
      exact ValuationSubring.mem_comap.1 (h_mem_hyp_3486 _ _ (Finset.mem_coe.1 ((hmem _ _ _ _).2 _)))
  · intro S' hS'
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hS'
    let eq := Fintype.equivFin (∀ j, Fin (n j (s j).1 (s j).2))
    refine ⟨Fintype.card (∀ j, Fin (n j (s j).1 (s j).2)), fun t => A s (eq.symm t), fun t => B s (eq.symm t),
      fun t => ⟨Finset.mem_coe.2 (hA _ _), fun m => Finset.mem_coe.2 (hB' _ _ _)⟩, ?_⟩
    have h1 : algebraMap ArtinGaloisStruct462 F (∏ j, c j) * ∏ j, i j (φ j) = ∏ j, i j (algebraMap ArtinGaloisStruct462 (E j) (c j) * φ j) := by
      simp only [map_prod, map_mul, AlgHom.commutes, Finset.prod_mul_distrib]
    rw [h1, prod_eq_of_sum_lem_42 hB hP i e x hx _ (fun j => n j (s j).1 (s j).2) (fun j => a j (s j).1 (s j).2)
      (fun j => f j (s j).1 (s j).2) fun j => hf j _ _]
    exact (eq.symm.sum_comp fun κ => sum_eq_lem_32 ArtinGaloisStruct462 (A s κ) (B s κ)).symm

end CoreArithmeticNs3562

public theorem core_arithmetic_eq_lem_11110 : IsCoreArithmeticEqPred288 := fun hB hM hP =>
  ⟨fun _ _ _ _ _ _ i _ _ _ _ _ _ hc e => CoreArithmeticNs3562.map hM i hc e, CoreArithmeticNs3562.sum_prod_mem_of_mvpoly_poly_lem hB hP⟩

end Arithmetic2.AbelianHeights.Dual
