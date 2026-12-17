import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe30

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332.IntermediateFieldMvpolyNs32
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial aux_sym_4729.aux_sym_6412
open aux_sym_3620 (AuxNs6792 AuxNs781)

open IntermediateField in
theorem le_of_intermediate_field_complex_lem_9 {d b : ℕ} {K : IntermediateField ℚ ℂ} (h : AuxNs317 d K) {ζ : ℂ} (a : aux_sym_1701 b ζ) :
    0 < d ∧ ∃ K', AuxNs317 (d * b) K' ∧ ζ ∈ K' ∧ K ≤ K' ∧ K.relrank K' ≤ b := by
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  obtain ⟨P, p0, p1, -, p2⟩ := a
  have q0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 p0
  have aux_sym_1492 := (Polynomial.aeval_map_algebraMap L ζ P).trans p2
  have i : IsIntegral L ζ := IsAlgebraic.isIntegral ⟨_, q0, aux_sym_1492⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮ζ⟯
  have := Module.Free.of_divisionRing (adjoin ℚ (Set.range t)) L
  have f : Module.finrank L L⟮ζ⟯ ≤ b := (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ aux_sym_1492) q0).trans (Polynomial.natDegree_map_le.trans p1))
  have le : L.restrictScalars ℚ ≤ (L⟮ζ⟯.restrictScalars (adjoin ℚ (Set.range t))).restrictScalars ℚ :=
    fun z m => L⟮ζ⟯.algebraMap_mem ⟨z, m⟩
  have fd : FiniteDimensional (adjoin ℚ (Set.range t)) L⟮ζ⟯ := Module.Finite.trans L L⟮ζ⟯
  refine ⟨Module.finrank_pos.trans_le a3, _, ⟨m, t, L⟮ζ⟯.restrictScalars _, a1, fd,
    (Module.finrank_mul_finrank (adjoin ℚ (Set.range t)) L L⟮ζ⟯).ge.trans (Nat.mul_le_mul a3 f), rfl⟩, mem_adjoin_simple_self L ζ, le, ?_⟩
  rw [relrank_eq_rank_of_le le]
  exact (Module.finrank_eq_rank L L⟮ζ⟯).ge.trans (Nat.cast_le.2 f)
theorem mem_of_complex_finset_lem_2 (s : Finset ℂ) : ∃ d K, AuxNs317 d K ∧ ∀ z ∈ s, z ∈ K := by
  obtain ⟨r, e, b, hb, H⟩ := aux_sym_3620.AuxNs54.intermediate_field_finrank_le_of_finset_lem_4 s
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  exact ⟨_, _, ⟨r, b, _, hb, a1, a2, rfl⟩, fun z m => IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ m⟩
theorem aux_decl_934 (b : ℕ) : aux_sym_8248 2 b * b ≤ aux_sym_8248 3 b := by
  have h := Nat.lt_two_pow_self (n := b)
  have := Nat.mul_le_pow (a := 2) (by decide) (2 ^ b)
  exact (Nat.mul_le_mul_left _ h.le).trans ((pow_add 2 (2 ^ b) b).ge.trans
    (Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ 2 ^ b by omega)))
theorem aux_sym_373 {ω c c' d b e : ℕ} (d0 : 0 < d) (aux_sym_3389 : 0 < b) (e0 : 0 < e) (o : (ω : ℝ) ≤ c * ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)))
    (l : aux_sym_8248 3 b * (c + 1) ^ b ≤ c') : ((aux_sym_8248 2 b * (ω + 1) ^ b : ℕ) : ℝ) ≤ c' * (d : ℝ) ^ (1 / (e : ℝ)) := by
  have x1 : 1 ≤ ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)) := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.mul_pos d0 aux_sym_3389)) (by positivity)
  have aux_sym_9368 := pow_le_pow_left₀ (by positivity) ((add_le_add o x1).trans_eq (add_one_mul _ _).symm) (b * e)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos aux_sym_3389 e0).ne'] at aux_sym_9368
  have aux_sym_9616 : (ω + 1) ^ (b * e) ≤ (c + 1) ^ (b * e) * (d * b) := by exact_mod_cast aux_sym_9368
  refine aux_sym_3620.aux_sym_7040.aux_le_lem_9371 e0 (le_trans ?_ (Nat.mul_le_mul_right d (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (aux_decl_934 b)).trans l) e)))
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (aux_sym_9616.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow e0.ne' b))))).trans_eq ?_
  ring

section
variable {D : AuxStruct54} {κ : Type} {r k l n δ : ℕ} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ} {Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ}
  {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : AuxStruct68 D θ θ' Θ k l a) {y : aux_sym_3583 D.n ℝ} {V : Set (aux_sym_3583 D.n ℝ)} {K K' : IntermediateField ℚ ℂ}
include h
theorem aux_sym_173 (u : y ∈ D.X) (P : MvPolynomial (Fin r) ℂ) :
    (∀ x ∈ aux_decl_194 D.L D.y₀ θ' {y}, eval x P = 0) ↔ ∀ s : ℂ, s ≠ 0 → eval (s • Θ y) P = 0 := by
  rw [h.cone y u]
  refine ⟨fun w s z => w _ ⟨y, rfl, s, z, rfl⟩, ?_⟩
  rintro w _ ⟨_, rfl, s, z, rfl⟩
  exact w s z
theorem aux_sym_10146 (u : y ∈ D.X) {ι : Type} (c : ι → Fin r) {P : MvPolynomial ι ℂ} (v : P.IsHomogeneous n) :
    (∀ j, eval (AuxNs283 (fun i => a (c i, j)) (θ y)) P = 0) ↔ eval (Θ y ∘ c) P = 0 := by
  obtain ⟨s, s0, e⟩ := h.par y u
  have t : ∀ j, AuxNs283 (fun i => a (c i, j)) (θ y) = (s * Θ y j ^ l) • (Θ y ∘ c) := fun j => funext fun i =>
    (congrFun e (c i, j)).trans (by simp only [Pi.smul_apply, smul_eq_mul, Function.comp]; ring)
  obtain ⟨j, z⟩ := Function.ne_iff.1 (h.inv y u).1
  simp only [t, aux_sym_2832.aux_lem_5346 v]
  exact ⟨fun w => (mul_eq_zero.1 (w j)).resolve_left (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ z))),
    fun w j => mul_eq_zero_of_right _ w⟩
theorem aux_lem_15603 {ω : ℝ} (c : AuxNs6792 D.X Θ K δ V) (o : δ ≤ ω) : mvpolyComplexCoeffDef_13 D.L D.y₀ θ' K ω V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨𝒢, fun P m => ⟨(g P m).1.elim fun n v => (Nat.cast_le.2 (v.2.totalDegree_le.trans v.1)).trans o, (g P m).2⟩,
    Set.ext fun y => and_congr_right fun u => forall₂_congr fun P m => (g P m).1.elim fun n v => .trans ?_ (aux_sym_173 h u P).symm⟩
  exact ⟨fun w s _ => (aux_sym_2832.aux_lem_5346 v.2 s _).trans (mul_eq_zero_of_right _ w), fun w => one_smul ℂ (Θ y) ▸ w 1 one_ne_zero⟩
theorem aux_lem_3649 (le : K ≤ K') (aux_sym_7136 : ∀ m, a m ∈ aux_sym_9773 κ K') (c : mvpolyComplexCoeffDef_13 D.L D.y₀ θ' K δ V) : AuxNs6792 D.X θ K' (k * δ) V := by
  obtain ⟨𝒮, g, rfl⟩ := c
  refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, ∃ j, Q = bind₁ (fun i => a (i, j)) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun u => ⟨fun w => ?_, fun w P m => (aux_sym_173 h u P).2 ((aux_sym_215 P _).2 fun n o =>
      (aux_sym_10146 h u id (homogeneousComponent_isHomogeneous n P)).1 fun j => (aux_sym_2832.eval_eq_lem_132 _ _ _).symm.trans (w _ ⟨P, m, n, o, j, rfl⟩))⟩⟩ <;>
    rintro _ ⟨P, m, n, o, j, rfl⟩
  · exact ⟨⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), (homogeneousComponent_isHomogeneous n P).aeval _
      fun i => h.hom.2 _⟩, aux_iff_lem_728.1 (of_mvpoly_lem_41 (aux_mem_lem_1587 n (aux_iff_lem_728.2 fun i => le ((g P m).2 i))) fun i => aux_sym_7136 _)⟩
  · exact (aux_sym_2832.eval_eq_lem_132 _ _ _).trans ((aux_sym_10146 h u id (homogeneousComponent_isHomogeneous n P)).2 ((aux_sym_215 P _).1 ((aux_sym_173 h u P).1 (w P m)) n o) j)
theorem aux_lem_21834 (c : AuxNs6792 D.X θ Set.univ δ V) : ∃ δ' d K, AuxNs317 d K ∧ AuxNs6792 D.X Θ K δ' V := by
  classical
  obtain ⟨𝒢, g1, g2⟩ := aux_sym_1281 (θ := Θ) (Y := V) (L := Set.univ) fun _ _ v w => Submodule.subset_span ⟨v, fun _ => trivial, w⟩
  obtain ⟨𝒮, g, rfl⟩ := c
  choose! j aux_sym_7167 using fun G m => (g1 G m).1
  obtain ⟨d, K, aux_sym_5336, aux_sym_5555⟩ := mem_of_complex_finset_lem_2 (𝒢.biUnion coeffs)
  refine ⟨𝒢.sup j, d, K, aux_sym_5336, 𝒢, fun G m => ⟨⟨j G, Finset.le_sup (f := j) m, aux_sym_7167 G m⟩, fun ν => ?_⟩, Set.ext fun y =>
    ⟨fun w => ⟨w.1, fun G m => (g1 G m).2.2 y w⟩, fun w => ⟨w.1, fun G m => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact aux_sym_5555 _ (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩)
  obtain ⟨-, t, e, P, p1, p2, aux_sym_838⟩ := h.inv y w.1
  obtain ⟨⟨n, -, v⟩, -⟩ := g G m
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (aux_sym_838 x u).2 z
    rw [aux_sym_2832.eval_eq_lem_132, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (aux_sym_838 x u).1 i, mul_comm], aux_sym_2832.aux_lem_5346 v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have := g2 _ w.2 _ _ ((v.aeval P p1).mul (p1 t)) fun x u => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (u.2 G m)))
  exact (key y w.1 p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)
end

theorem aux_sym_7180 (aux_sym_5033 : mvpolyComplexEvalDef_25) (dim : auxDef_10271) : auxDef_12483 := fun D M κ _ r θ θ' Θ k l a ζ ζ' b C C' aux_sym_6518 ch aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 al aux_sym_3384 co h le Γ u g V hV => by
  obtain ⟨⟨δ, c⟩, h⟩ := h Γ u g V hV
  refine ⟨?_, fun δ d e K e0 f z c => ?_⟩
  · obtain ⟨δ', d, K, f, 𝒢, g1, g2⟩ := aux_lem_21834 ch c
    obtain ⟨d', K', f', z, o⟩ := F.aux_lem_28220 f aux_sym_3384
    exact ⟨δ', d', K', f', z, aux_lem_15603 ch ⟨𝒢, fun P m => ⟨(g1 P m).1, fun ν => o ((g1 P m).2 ν)⟩, g2⟩ le_rfl⟩
  obtain ⟨d0, K', f', z', aux_sym_2730, rk⟩ := le_of_intermediate_field_complex_lem_9 f al
  have aux_sym_7136 : ∀ m, a m ∈ aux_sym_9773 κ K' := fun m => aux_iff_lem_728.2 fun i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have aux_sym_3389 : 0 < b := by omega
  obtain ⟨aux_sym_4494, ω, o, n, h⟩ := h _ _ (b * e) K' (Nat.mul_pos aux_sym_3389 e0) f' z' (aux_lem_3649 ch aux_sym_2730 aux_sym_7136 c)
  have o' := aux_sym_373 d0 aux_sym_3389 e0 o ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)).trans (le δ e))
  refine ⟨aux_sym_4494, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow aux_sym_3389.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => aux_sym_5033 _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) aux_sym_2730 rk aux_sym_6691
    ((Fintype.card_fin r).trans_le aux_sym_5404) (aux_sym_3055.trans aux_sym_6691) aux_sym_9087 aux_sym_8407 aux_sym_9490 fun j i => ⟨ch.hom.2 _, aux_iff_lem_728.1 (aux_sym_7136 _)⟩
  refine ⟨⟨_, aux_lem_15603 ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.of_mvpoly_subfield_lem_6 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    aux_sym_4648 _ (fun y m => ⟨aux_sym_2416 m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (aux_sym_10146 ch (aux_sym_2416 m) c v.2).1 (p2 c y m))⟩) fun Y aux_sym_2778 y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((aux_sym_2778 m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C (k * δ) 1 * (d * b) ≤ C' δ 1 * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (aux_decl_934 b))
      (le_trans (by omega) (Nat.le_self_pow aux_sym_3389.ne' _))).trans (le δ 1))
  exact_mod_cast Nat.pow_le_pow_left this aux_sym_6518
end aux_sym_4729.AuxNs6332.IntermediateFieldMvpolyNs32
