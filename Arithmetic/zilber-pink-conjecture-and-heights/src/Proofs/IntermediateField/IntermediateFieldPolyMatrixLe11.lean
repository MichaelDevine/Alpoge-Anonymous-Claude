import Proofs.Galois.GaloisIntermediateFieldPolyEq9
import Proofs.Matrix.MatrixSubmoduleLinearMap55

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Top.AuxNs6648
open Polynomial Finset IntermediateField Module
theorem poly_finrank_le_of_prime_lem (s : Finset aux_sym_6424) (n : ℕ) (cm : ∀ E ∈ s, Lie.aux_sym_3590 E) {r : ℕ} (aux_sym_8942 : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((AuxNs78 (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.aux_sym_3590 E ∧
      AuxNs4126 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
  have aux_sym_8663 : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have aux_sym_9945 : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero aux_sym_8663 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ AuxNs78 (n * n) (r ^ (n * n + 1)), star a = a := fun a h => aux_eq_lem_13018 (Set.mem_iUnion.1 h).choose_spec
  let S := (AuxNs78 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(AuxNs78 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := AuxNs78 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((aux_sym_9945 z).2 h)))
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    AuxStruct23.aux_decl_76 ?_⟩, fun ν aux_sym_2268 h f aux_sym_1403 d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ AuxNs78 _ _ := Set.mem_iUnion.2 ⟨_, aux_lem_12710 σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((aux_sym_9945 z).1 h) aux_sym_8663.ne')).symm
      exact ⟨.inl (.inr (aux_lem_12710 σ h)), by rw [k _ h, k _ (aux_lem_12710 σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := aux_lem_314 (m := n * n) aux_sym_2268 p h (by omega) aux_sym_1403 (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, aux_lem_29 re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : aux_sym_6424 => finrank ℚ E) hE)
    omega
end aux_sym_6671.Top.AuxNs6648
namespace aux_sym_6671.aux_sym_3000.AuxNs3592
open Matrix Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_8566 aux_sym_6671.Top.AuxNs5526 Submodule
open AuxNs6498 (finrankDef_2 aux_sym_6058)
set_option maxSynthPendingDepth 3 in
theorem comap_of_matrix_lem_3 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (sp : aux_sym_2902.auxDef_11408) {D : AuxStruct54} {c 𝔱 U} (b : aux_sym_6058 D c 𝔱) (r : finrankDef_2 c 𝔱 U) {D₁ : AuxStruct54} {φ : aux_sym_9930 D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, aux_sym_7755 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    AuxNs3273 c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have aux_sym_1596 := ((aux_sym_5655 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (linear_map_eq_of_matrix_lem_2 inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := aux_eq_lem_1586 hom ℝ
  have hq := aux_eq_lem_1586 hom ℚ
  have aux_sym_1384 := aux_eq_lem_6078 la
  have aux_sym_3994 := aux_eq_lem_14906 φ
  rw [← aux_sym_3994] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → AuxNs64.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.aux_sym_10258 D₁ D α (c - aux_sym_4062 α *ᵥ D₁.y₀) ∧
      D.aux_sym_179 U c = (aux_sym_4062 α *ᵥ · + (c - aux_sym_4062 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := k _ rfl
    ⟨⟨aux_sym_5336, b, r⟩, ⟨aux_sym_3994 ▸ aux_sym_5555, inj, la⟩, ⟨(add_sub_cancel _ _).symm, aux_sym_3994 ▸ aux_sym_3657⟩, aux_sym_9236⟩
  intro α eα
  simp only [← eα] at iq hq hr aux_sym_1384 z
  clear eα aux_sym_3994 la hom inj φ
  have aux_sym_1028 : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ aux_sym_4062 α *ᵥ v = aux_sym_4062 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have aux_sym_5652 : ∀ x, x ∈ aux_sym_4713 U ↔ ∃ z, aux_sym_4062 α *ᵥ z = x := fun x => by
    rw [aux_sym_1384, aux_lem_7492]; exact exists_congr fun z => and_iff_right aux_lem_29828
  have aux_sym_1168 : aux_sym_3505 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨aux_lem_1043 x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => aux_sym_1028 x x', by rw [← eq_of_matrix_lem_481, e]⟩⟩
    refine (map_injective_of_injective iq ((aux_sym_1384.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, aux_sym_1028 x x'⟩
    · obtain ⟨v, rfl⟩ := (aux_sym_5652 w).1 c.1
      rw [← neg_mem_iff, ← aux_eq_lem_12914 t.1.1 c.2, e, e, aux_lem_7492]
      exact ⟨_, b ⟨aux_lem_29828, _, rfl⟩, rfl⟩
  have aux_sym_1771 : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun a => aux_iff_lem_1823.trans
    ((forall₂_congr fun x _ => by rw [aux_eq_lem_10312, neg_eq_zero]).trans (b.2.1 a).symm)
  have h_step_23122 : ∀ y ∈ aux_sym_4713 𝔱, ∀ a ∈ aux_sym_4713 U, y - a ∈ aux_sym_4713 (D.aux_sym_5619 U) → a ∈ aux_sym_4713 𝔱 := fun y p a q o => aux_sym_1771 ▸ aux_iff_lem_1689.2 fun s w => by
    have n := mem_of_submodule_lem_51 (L := D.L) (W := aux_sym_4713 U) (fun x a x' b => aux_sym_7515 (r.2.1 x a x' b)) s w
    refine aux_eq_zero_lem_700 sp t.1 aux_sym_1596 (n a q) (aux_iff_lem_1689.2 fun u m => ?_)
    have := aux_sym_211 (L := D.L) s u (y - a)
    rwa [aux_iff_lem_1689.1 o u m, aux_iff_lem_1689.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, aux_iff_lem_1689.1 (aux_sym_1771.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have aux_sym_2778 := h_step_23122 c b.1.2.2 _ ((aux_sym_5652 _).2 ⟨_, rfl⟩) (aux_iff_lem_1689.2 fun u m => by
    obtain ⟨v, rfl⟩ := (aux_sym_5652 u).1 m
    rw [aux_eq_lem_10312, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, aux_sym_1384, Submodule.map_top]
  have fr := fun V : aux_sym_5898 D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : finrankDef_2 D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨aux_sym_1168.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← aux_sym_1384, r.2.2.1],
    fun x _ n => (aux_lem_21033 D₁ n).elim fun y q => iq ((r.2.2.2 _ (aux_sym_1384.ge ⟨x, trivial, rfl⟩) (aux_sym_209 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← aux_eq_lem_5927, ← aux_sym_1028, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, aux_sym_4062 α *ᵥ x + (c - aux_sym_4062 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (aux_sym_10676 _ _ _ _ _ _ aux_sym_1168 x ⟨p, aux_lem_29828⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from aux_sym_1028 x x' ▸ b.1.2.1 _ p _ q, comap_iff_of_matrix_lem.2 aux_sym_2778⟩, fun a => ⟨fun p x q =>
    iq ((aux_sym_1028 a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 aux_lem_29828)⟩, r1⟩, ⟨hq, ⟨z, Top.U.linear_map_iff_lem_11.2 fun φ ψ =>
        have := aux_lem_33201.1 (sub_mem b.1.2.2 aux_sym_2778); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (aux_sym_5652 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, aux_sym_8753⟩ := eq_zero_of_submodule_lem_9 U (fun w => aux_sym_122.aux_sym_5360 t.1) s
    have o : s - u ∈ D.aux_sym_5619 U := aux_iff_lem_1823.2 fun x m => aux_sym_122.aux_sym_5360 t.1 (by
      rw [mulVec_sub, aux_eq_lem_10312]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [aux_eq_lem_8861, aux_sym_8753 _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, aux_iff_lem_1369.1 (h_step_23122 _ (aux_sym_7515 w) _ (aux_sym_7515 u1)
      ((congrArg (· ∈ aux_sym_4713 (D.aux_sym_5619 U)) (funext fun _ => Rat.cast_sub _ _)).mp (aux_sym_7515 o)))⟩
    have := aux_iff_lem_1823.1 o _ (aux_sym_1384.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← aux_sym_1028, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show aux_sym_8218 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (aux_lem_19315 D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (aux_sym_5652 Y).1 a
    refine ⟨_, exp_mem_lem_9 Y x0, ?_⟩
    have := aux_eq_lem_8174 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := aux_sym_4062 α) (A' := ad D.L ℝ (aux_sym_4062 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [aux_eq_lem_10312, aux_eq_lem_10312 (aux_sym_4062 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end aux_sym_6671.aux_sym_3000.AuxNs3592
