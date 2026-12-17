import Proofs.Matrix.MatrixComplexFinsetEq14
import Proofs.IntermediateField.IntermediateFieldValuationMatrixEq
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_9078.aux_sym_3096 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_10798)
open aux_sym_9078.aux_sym_10572 (aux_eq_lem_13081)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem of_ring_hom_lem_108 (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem aux_lem_26022 (l : ℕ) : AuxNs51 l (1 : AuxNs196 (g + r) ℤ) :=
  ⟨(submatrix_one _ aux_injective_lem_214).symm.subst
    (motive := (AuxNs1940 32 · 1)) (aux_sym_918.aux_sym_7878 _ _), by rw [transpose_one, one_mul, mul_one]; exact aux_sym_918.aux_sym_7878 _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((aux_sym_7858 g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem eq_of_ring_hom_complex_lem_77 (aux_sym_6922 : ringHomComplexDef_50) (aux_sym_2410 : complexDef_72) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (aux_sym_7789 : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : aux_sym_6119 g M} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (h0 : aux_sym_2832.co M T (none, c₀) ≠ 0) {u : AuxStruct24 (g + r) → L}
    (hu : ∀ a, j (u a) = aux_sym_2578 l c₀ T a) {x : aux_sym_3063 g r M → L} (hx : ∀ c, j (x c) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M) (s2 : s (aux_sym_10798 (2 * l) 1) = aux_sym_10798 (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (aux_sym_3063 g r M)} (q : finsetDef_90 Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, aux_sym_8115 l a → v (σ (u a) - u a) < 1) (a : AuxStruct24 (g + r)) (ha : aux_sym_8115 l a) : σ (u a) = u a := by
  have aux_sym_7933 := hl.pos
  obtain ⟨O, hO⟩ := of_ring_hom_lem_108 v j
  obtain ⟨A, -, k, hk⟩ := aux_sym_6922 g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (aux_sym_7288.aux_sym_9820 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, aux_sym_7288.aux_sym_9820, eq_of_complex_lem_637, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (AuxNs6879.aux_lem_5761 (8 * k * d * l ^ 3))
  have y := aux_sym_7789 (M * l) (by positivity)
  have := (aux_sym_2410 g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (aux_eq_lem_12235 _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (aux_lem_26022 l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem aux_lem_3883 (aux_sym_6922 : ringHomComplexDef_50) (aux_sym_2410 : complexDef_72) (aux_sym_10045 : intermediateFieldFinrankCardDef_2) (aut : F.auxDef_11238) : mvpolyAevalDef_20 := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O aux_sym_9003 aux_sym_6212 aux_sym_2337 ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.aux_sym_5190.1
  obtain ⟨c, aux_sym_10045⟩ := aux_sym_10045 g r M m n lw
  obtain ⟨aux_sym_7014, aux_sym_619, -⟩ := aux_sym_10045 L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (AuxNs187 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (AuxNs187 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[AuxNs187 T] L, ∃ σ : L ≃ₐ[AuxNs187 T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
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
  have aux_sym_5270 : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have aux_sym_8046 : ∀ a, aux_sym_8115 l a → T 0 ^ X ^ c * G.U l a ∈ aux_sym_4464 T ∧ T 0 ^ X ^ c * G.U' l a ∈ aux_sym_4464 T := fun a h =>
    ⟨aux_sym_3308 _ _ aux_sym_5270 (by rw [← mul_assoc]; push_cast; exact (aux_sym_619 a h _ (.inr le_rfl)).1),
      aux_sym_3308 _ _ aux_sym_5270 (by rw [← mul_assoc]; push_cast; exact (aux_sym_619 a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * aux_sym_1037 T J) = 1 := (aux_sym_6589 _).trans ((congrArg _ (fx _ _ (mul_mem (aux_sym_4469 0) (aux_sym_8037 (AuxNs187 T) aux_sym_4469 J)))).trans aux_sym_2337)
  have aux_sym_6643 := aux_eq_lem_13081 v (le _ (aux_sym_1568 T 0)) (le _ (aux_sym_8037 (aux_sym_4464 T) (aux_sym_1568 T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | aux_sym_8115 l a} ∪ G.U' l '' {a | aux_sym_8115 l a},
      T 0 ^ e * a ∈ aux_sym_4464 T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (aux_sym_3042 σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, aux_sym_4469 0⟩ : AuxNs187 T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← aux_sym_6589]; exact x)
    rwa [map_mul, map_pow, fx σ _ (aux_sym_4469 0), ← mul_sub, map_mul, map_pow, aux_sym_6643, one_pow, one_mul] at this
  have h_step_44968 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, aux_sym_8407, k, aux_sym_6691⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (aux_sym_1568 T 0) 0) (h_step_22386 i))
    exact x.ne (aux_eq_lem_13081 v x.le (le b aux_sym_8407) (by rw [aux_sym_6691, map_pow, w, one_pow]))
  have aux_sym_1123 : Countable (AuxNs187 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have aux_sym_9065 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (AuxNs187 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, aux_sym_8753⟩ : ∃ Q, finsetDef_90 Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : aux_sym_3063 g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (mul_mem (h_step_22386 χ) (prod_mem (t := Q.erase c) fun c _ => h_step_22386 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (aux_sym_8037 (aux_sym_4464 T) h_step_22386 P)) (hP ▸ aux_sym_6643)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact aux_eq_lem_13081 v (le _ (h_step_22386 _)) (le _ (h_step_22386 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩, ok⟩ := ok
  obtain ⟨aux_sym_638, aux_sym_4960⟩ := ok l hl
  have h_step_22422 : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, aux_sym_638, map_one, aux_sym_10798, ← zpow_natCast, ← AuxNs6879.eq_of_complex_lem_256, ← AuxNs6879.aux_lem_5761 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := aux_eq_lem_12235 v n0 r
    have aux_sym_6612 : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq aux_sym_6612).1 (aux_eq_lem_4209 v (aux_sym_7789 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one aux_sym_6612, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (aux_sym_1568 T 0) 0) (aux_mem_lem_2043 (aux_sym_7014 k)))
  have s1 : s (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M := aux_sym_6135 ▸ (hs _).trans (congrArg G.j (h_step_44968 _))
  have s2 : s (aux_sym_10798 (2 * l) 1) = aux_sym_10798 (2 * l) 1 := aux_sym_638 1 ▸ (hs _).trans (congrArg G.j (h_step_22422 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [h_step_44968 i, h_step_22422 k, eq_of_ring_hom_complex_lem_77 v aux_sym_6922 aux_sym_2410 lw M0 hl aux_sym_7789 G.j a1 a3 (fun a => (aux_sym_4960 a).1) (fun c => (aux_sym_1912 c).1) hs s1 s2 (fun _ => h_step_44968 _)
      (fun _ => le _ (h_step_22386 _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (aux_sym_8046 a h).1) a h,
    eq_of_ring_hom_complex_lem_77 v aux_sym_6922 aux_sym_2410 lw M0 hl aux_sym_7789 G.j a2 aux_sym_6438 (fun a => (aux_sym_4960 a).2) (fun c => (aux_sym_1912 c).2) hs s1 s2 (fun _ => h_step_44968 _)
      (fun _ => le _ (h_step_22386 _)) q aux_sym_8753 (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (aux_sym_8046 a h).2) a h]

end aux_sym_2832.aux_sym_10572
