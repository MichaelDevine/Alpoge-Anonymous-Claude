import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.MvPolynomial.MvpolyMatrixFinrank16
import Proofs.Valuation.ValuationMatrixLocalRingLe
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff
import Proofs.Matrix.MatrixSubmoduleLinearMapEq3
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_10572
open Matrix Complex aux_sym_9078.aux_sym_6091 aux_sym_9078.aux_sym_6397 aux_sym_9078.aux_sym_3096
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : AuxStruct24 g → L}

theorem aux_lem_3642 (l : ℕ) (hl : Odd l) (S : aux_sym_10109 (2 * l) ζ u) (H : aux_sym_1148 (2 * l) u) (aux_sym_7789 : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : AuxNs369 l ζ)
    (G : aux_sym_8606 v l u) {A : AuxNs196 g ℤ} (hA : AuxNs1940 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : AuxStruct24 g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using aux_sym_7789 2 two_ne_zero
  have aux_sym_7933 : l ≠ 0 := hl.pos.ne'
  have c := aux_lem_26172 v l hl S H h2 (aux_sym_7789 l aux_sym_7933) P G (aux_sym_918.aux_sym_7878 32 1) hA (aux_eq_lem_12235 v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have aux_sym_1175 : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => aux_sym_1175.mul_dvd (hA i j) (aux_sym_918.aux_lem_27892 c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * aux_sym_251 (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, aux_eq_lem_15237 S, aux_sym_251, aux_sym_251, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := aux_lem_3782 v S H (Int.natCast_ne_zero.2 aux_sym_7933) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, aux_eq_lem_14873 S (b := 32 * l * aux_sym_251 (of B *ᵥ a) a)
    (2 * aux_sym_251 (of B *ᵥ a) m + 2 * aux_sym_251 (of B *ᵥ m) a + 4 * l * aux_sym_251 (of B *ᵥ m) m) (by
      simp only [aux_sym_251, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, aux_eq_lem_4209 v (aux_sym_7789 (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', aux_eq_lem_25 S, one_pow, one_mul]) x, one_mul]

theorem aux_eq_lem_13081 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem eq_of_ring_hom_complex_lem_77 (aux_sym_6922 : auxDef_5028) (sys : auxDef_11178) {M l : ℕ} (lv : AuxNs34 g M) (hl : Odd l) (aux_sym_7789 : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : aux_sym_6119 g M} {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (h0 : aux_sym_9136 M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = aux_sym_10798 (2 * l) k)
    (hu : ∀ a, j (u a) = aux_decl_215 l c₀ τ a) {x : aux_sym_6119 g M → L} (hx : ∀ c, j (x c) = aux_sym_177 M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (aux_sym_6119 g M)} (q : finsetCardDef_52 T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : AuxStruct24 g) : σ (u a) = u a := by
  have aux_sym_7933 := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_7933.ne'
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := aux_sym_6922 g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have aux_sym_3759 : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ aux_sym_3759 (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine aux_lem_3642 (ζ := ζ) v l hl (of_ring_hom_lem_185 j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) aux_sym_7789 (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (aux_sym_918.aux_sym_7137 (mul_dvd_mul_left 2 lv.1)
      (aux_sym_918.aux_sym_10467 (aux_sym_918.aux_lem_27892 (mk.aux_sym_6375 _ _ aux_sym_3759 (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, aux_decl_215, div_eq_inv_mul] using aux_lem_15725 S.1 (aux_sym_9136 M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := AuxNs6879.eq_of_complex_lem_160 ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, aux_decl_215, aux_sym_177, aux_sym_3191, aux_sym_9136]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← AuxNs6879.eq_of_complex_lem_256]
    exact (congrArg ex (by push_cast; field_simp)).trans (AuxNs6879.aux_lem_5761 k)
end

theorem aux_lem_21549 (aux_sym_6922 : auxDef_5028) (sys : auxDef_11178) (aux_sym_10045 : intermediateFieldComplexCardDef) (aut : F.auxDef_11238) : aevalDef_7 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O aux_sym_9003 aux_sym_6212 aux_sym_2337 ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, aux_sym_10045⟩ := aux_sym_10045 g M m n lv.1 M0
  obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_sym_10045 L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[AuxNs187 T] L, ∃ σ : L ≃ₐ[AuxNs187 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have aux_sym_4469 : ∀ i, T i ∈ AuxNs187 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[AuxNs187 T] L, ∀ a ∈ AuxNs187 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have aux_sym_3042 : ∀ σ : L ≃ₐ[AuxNs187 T] L, ∀ a ∈ aux_sym_4464 T, σ a ∈ aux_sym_4464 T := fun σ a => mem_of_ring_hom_lem_7 (σ : L →+* L) fun i => fx σ _ (aux_sym_4469 i)
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[AuxNs187 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ aux_sym_4464 T, v a ≤ 1 := fun a h => (aux_sym_6589 a).trans_le ((O.valuation_le_one_iff _).2 (aux_iff_lem_386.1 (aux_sym_3042 σ₂ a h) O aux_sym_9003 aux_sym_6212))
  have aux_sym_3308 : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ aux_decl_700 T → a ∈ aux_sym_4464 T := fun k a aux_sym_5270 h => by
    have := mul_mem (aux_mem_lem_207 T (k : ℚ)⁻¹) (aux_mem_lem_2043 h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 aux_sym_5270)] at this
  have aux_sym_7789 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k aux_sym_5270 => aux_eq_lem_13081 v (aux_sym_7145 v k) (le _ (aux_mem_lem_207 T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 aux_sym_5270), map_one])
  have h_step_22386 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_sym_3308 N _ D.mod.pos.ne' (D.mod.hs i).1
  have aux_sym_5270 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have aux_sym_8046 : ∀ a, G.U a ∈ aux_sym_4464 T ∧ G.U' a ∈ aux_sym_4464 T := fun a =>
    ⟨aux_sym_3308 _ _ aux_sym_5270 (by push_cast; exact (aux_sym_619 a).1), aux_sym_3308 _ _ aux_sym_5270 (by push_cast; exact (aux_sym_619 a).2)⟩
  have w : v (T 0 * aux_sym_1037 T J) = 1 := (aux_sym_6589 _).trans ((congrArg _ (fx _ _ (mul_mem (aux_sym_4469 0) (aux_sym_8037 (AuxNs187 T) aux_sym_4469 J)))).trans aux_sym_2337)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ aux_sym_4464 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (aux_sym_3042 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← aux_sym_6589]; exact e)
  have h_step_44968 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, aux_sym_8407, k, aux_sym_6691⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (h_step_22386 i)
    exact x.ne (aux_eq_lem_13081 v x.le (le b aux_sym_8407) (by rw [aux_sym_6691, map_pow, w, one_pow]))
  have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, aux_sym_8753⟩ : ∃ Q, finsetCardDef_52 Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : aux_sym_6119 g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (mul_mem (h_step_22386 χ) (prod_mem (t := Q.erase c) fun c _ => h_step_22386 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (aux_sym_8037 (aux_sym_4464 T) h_step_22386 P))
        (hP ▸ aux_eq_lem_13081 v (le _ (aux_sym_1568 T 0)) (le _ (aux_sym_8037 (aux_sym_4464 T) (aux_sym_1568 T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (h_step_22386 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact h_step_44968 i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, aux_sym_10798, ← zpow_natCast, ← AuxNs6879.eq_of_complex_lem_256, ← AuxNs6879.aux_lem_5761 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := aux_eq_lem_12235 v n0 r
    have aux_sym_6612 : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq aux_sym_6612).1 (aux_eq_lem_4209 v (aux_sym_7789 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one aux_sym_6612, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (aux_mem_lem_2043 (aux_sym_7014 k))
  · exact eq_of_ring_hom_complex_lem_77 v aux_sym_6922 sys lv hl aux_sym_7789 G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (aux_sym_1912 c).1) aux_sym_6135 hs (h_step_44968 _) (fun _ => h_step_44968 _)
      (fun a => le _ (aux_sym_8046 a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (aux_sym_8046 a).1) a
  · exact eq_of_ring_hom_complex_lem_77 v aux_sym_6922 sys lv hl aux_sym_7789 G.j a2 aux_sym_6438 ok.root (fun a => (ok.sys a).2) (fun c => (aux_sym_1912 c).2) aux_sym_6135 hs (h_step_44968 _) (fun _ => h_step_44968 _)
      (fun a => le _ (aux_sym_8046 a).2) q aux_sym_8753 (fun a => lt _ (.inr ⟨a, rfl⟩) (aux_sym_8046 a).2) a

end aux_sym_9078.aux_sym_10572
