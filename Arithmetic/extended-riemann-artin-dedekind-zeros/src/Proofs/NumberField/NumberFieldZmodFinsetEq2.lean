module

public import Proofs.NumberField.NumberFieldZmod

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_10207.NumberFieldZmodNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem aux_eq_lem_582 (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem aux_lem_30430 (G : AuxNs6046 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n)) (h : aux_sym_8728 D M') :
    AuxNs4925.aux_sym_5138 G M' hM (a, h) =
      zmodDef_268 b (G.M 0) (aux_sym_1850 b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * aux_sym_1850 b h) := by
  funext j
  rw [AuxNs4925.aux_sym_5138, AuxNs1938.zmod_eq_lem_221]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [zmodDef_268, e, map_add, Finsupp.add_apply, aux_eq_lem_582, aux_eq_lem_9834]
  push_cast
  rfl

theorem zmod_lem_96 (G : AuxNs6046 b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : aux_sym_8728 D (G.M 0)) (j : D) :
    ((AuxNs4925.aux_sym_5138 G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (AuxNs4925.aux_sym_5138 G M' hM).symm y
  have hy : y = AuxNs4925.aux_sym_5138 G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, AuxNs4925.aux_sym_5138, AuxNs1938.zmod_eq_lem_221, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem aux_eq_lem_7054 (G : AuxNs6046 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.aux_sym_246 = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [AuxNs6046.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.aux_sym_5529; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold AuxNs6046.aux_sym_246 AuxNs6046.finsetDef_11
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem aux_lem_16678 (G : AuxNs6046 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : aux_sym_1797) :
    ((AuxNs4925.aux_sym_5138 G M' hM).symm (AuxNs1072.top G j ω)).1 =
      ((AuxNs4925.aux_sym_5138 G M' hM).symm (AuxNs1072.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := aux_eq_lem_7054 G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.aux_sym_5529; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((AuxNs4925.aux_sym_5138 G M' hM).symm (AuxNs1072.top G i ω)).1 d =
      ((b.repr (AuxNs1072.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [zmod_lem_96]
    simp only [AuxNs1072.top, zmodDef_268, map_intCast, hbe, map_add, Finsupp.add_apply, aux_eq_lem_582]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem aux_lem_20165 (G : AuxNs6046 b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → auxDef_4947) (E : aux_sym_1797 → aux_sym_8728 D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → aux_sym_1797 → aux_sym_8728 D M'),
      (∀ j < G.N, (∀ k < G.n, aux_decl_574 (g j) (G.X k) = fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ∧
        aux_decl_574 (g j) G.Z = G.aux_sym_1100 j) ∧
      AuxNs2909 (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, aux_sym_297 (fun ω => aux_decl_574 (g j.1) (fun ω => zmodDef_268 b (G.M 0) (G.aux_sym_7269 0 ω)) ω ≠
        zmodDef_268 b (G.M 0) (aux_sym_1850 b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * aux_sym_1850 b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : auxDef_4947, j < G.N →
      (∀ k < G.n, aux_decl_574 g (G.X k) = fun ω => auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ∧
        aux_decl_574 g G.Z = G.aux_sym_1100 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := AuxNs1072.aux_lem_3381 G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, AuxNs4925.auxDef_13236 G M' hM, fun j => AuxNs4925.auxDef_6679 G M' hM j.1,
    fun j hj => hg j hj, AuxNs4925.aux_lem_31301 G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc aux_sym_297 (fun ω => aux_decl_574 (g j.1) (fun ω => zmodDef_268 b (G.M 0) (G.aux_sym_7269 0 ω)) ω ≠
        zmodDef_268 b (G.M 0) (aux_sym_1850 b (AuxNs4925.auxDef_13236 G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * aux_sym_1850 b (AuxNs4925.auxDef_6679 G M' hM j.1 ω)))
      ≤ aux_sym_297 (fun ω => ∃ k ∈ Finset.range G.n, aux_sym_1850 b (auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j.1 ω))) ≠
          aux_sym_1850 b (G.X k ω) + G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j.1 ω)) := by
        refine AuxNs325.aux_le_lem_3747 fun ω aux_sym_8036 => ?_
        by_contra hno
        push_neg at hno
        apply aux_sym_8036
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * aux_sym_1850 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have aux_sym_5944 : G.Z ((g j.1).1.symm ω) = G.aux_sym_1100 j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : AuxNs1072.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.Z ((g j.1).1.symm ω)) =
            AuxNs1072.lam G ω + G.aux_sym_246 * aux_sym_1850 b (G.aux_sym_491 j.1 ω) + (G.S : 𝓞 L) * aux_sym_1850 b (G.aux_sym_1100 j.1 ω) := by
          unfold AuxNs1072.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, aux_sym_5944]
          unfold AuxNs6046.aux_sym_246
          rw [Finset.sum_mul]
        show zmodDef_268 b (G.M 0) (G.aux_sym_7269 0 ((g j.1).1.symm ω)) = _
        rw [AuxNs1072.aux_eq_lem_6853 G, aux_eq_lem_2846, hsum, ← aux_lem_30430 G M' hM]
        have hp : (AuxNs4925.auxDef_13236 G M' hM ω, AuxNs4925.auxDef_6679 G M' hM j.1 ω) =
            (AuxNs4925.aux_sym_5138 G M' hM).symm (AuxNs1072.top G j.1 ω) :=
          Prod.ext (aux_lem_16678 G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (AuxNs1072.sum_le_lem_174 _ _).trans
          (Finset.sum_le_sum fun k hk => AuxNs1072.aux_le_lem_10660 G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end aux_sym_10207.NumberFieldZmodNs

end
