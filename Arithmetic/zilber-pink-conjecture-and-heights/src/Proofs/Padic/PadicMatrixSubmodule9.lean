import Proofs.Galois.GaloisNumberFieldMatrix41
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero4
import Proofs.Matrix.MatrixDetRingHom34

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.PadicMatrixNs4
open Matrix aux_sym_6671.E aux_sym_6671.E.AuxNs4262 aux_sym_6671.Z.AuxNs34 aux_sym_6671.L IsUltrametricDist
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
open W (aux_sym_816 auxDef_194)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {M a b r j : ℕ} {ε : aux_sym_5046 D.n ℚ_[l]} {α β : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ}

omit [Fact l.Prime] in
theorem aux_sym_6833 (sp : aux_sym_2902.auxDef_11408) (h : auxDef_194 D) : AuxStruct65 D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [aux_eq_lem_10312, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((aux_lem_31391 (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [aux_sym_8218]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem aux_sym_17 : 0 < l := (Fact.out : l.Prime).pos
theorem aux_decl_269 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem aux_sym_2007 {n : ℕ} {A : aux_sym_5046 n ℚ} (h : A ∈ aux_sym_10380 n) : ‖aux_decl_38 ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (aux_sym_10707 zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : aux_sym_5046 n ℚ} (h : AuxStruct101 (aux_sym_5249 l) A) (c : ‖aux_decl_38 ℚ_[l] A‖ ≤ 1) : A ∈ aux_sym_10380 n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := aux_sym_3308 (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((aux_sym_10707 zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (aux_sym_17 (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem aux_lem_16146 {n : ℕ} (A : aux_sym_5046 n ℚ) (k : ℤ) : ‖aux_decl_38 ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖aux_decl_38 ℚ_[l] A‖ := by
  rw [aux_eq_lem_5473, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem aux_sym_10578 (k : ℤ) : (l : ℚ) ^ k ∈ aux_sym_5249 l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(aux_sym_17 (l := l)).ne']⟩]
theorem aux_lem_33483 (h : α ∈ aux_sym_3254 D l M) : D.AuxNs199 D α := h.2.1.elim fun _ d => aux_lem_32542 d.2.1.isUnit h.1.1 h.1.2
theorem aux_lem_16902 (h : α ∈ aux_sym_3254 D l M) (h' : β ∈ aux_sym_3254 D l M) : α * β ∈ aux_sym_3254 D l M := by
  obtain ⟨γ, m, e⟩ := (aux_decl_215 l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (aux_decl_38 ℚ_[l]) α β).trans e)]
theorem aux_lem_7243 (h : α ∈ aux_sym_3254 D l M) : α⁻¹ ∈ aux_sym_3254 D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (aux_iff_lem_1976 aux_sym_17).1 h
  refine (aux_iff_lem_1976 aux_sym_17).2 ⟨(aux_lem_29732 (aux_lem_33483 h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem aux_iff_lem_142 (h : α ∈ aux_sym_3254 D l M) : aux_sym_10647 (l ^ j) α ↔ ‖aux_decl_38 ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖aux_decl_38 ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ aux_sym_3254 D l M, (∃ A, aux_sym_3395 A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖aux_decl_38 ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (aux_iff_lem_1976 aux_sym_17).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans aux_decl_269) j), ← zpow_natCast, ← _root_.zpow_neg, ← aux_lem_16146, Nat.cast_pow, ← zpow_natCast]
    exact ⟨aux_sym_2007, int (p.smul (aux_sym_10578 _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (aux_lem_7243 h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (aux_lem_7243 h)).2 q; ⟨pow_pos aux_sym_17 _, (det_lem_54 (aux_lem_33483 h)).ne_zero, A, B, p, q⟩⟩
theorem norm_iff_of_coprime_lem (c : M.Coprime l) (h : α ∈ aux_sym_3254 D l M) :
    ‖aux_decl_38 ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.aux_sym_5807 (M * l ^ a), aux_sym_5088 γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖aux_decl_38 ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖aux_decl_38 ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, aux_eq_lem_5473, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans aux_decl_269) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := aux_lem_29948 (aux_sym_8451 p); (k S (e ▸ t)).2 (aux_sym_2007 s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (aux_iff_lem_1976 aux_sym_17).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(aux_sym_17 (l := l)).ne']
  exact aux_lem_24660 (aux_lem_33483 h) (int (s.smul (aux_sym_10578 _)) ((k _ e).1 p)) e
theorem aux_sym_424 {n : ℕ} {c : ℝ} {g : aux_sym_5046 n ℚ_[l]} (h : 0 ≤ c) : aux_sym_8252 c g ↔ ‖g‖ ≤ c := (aux_sym_10707 h).symm
theorem aux_sym_1126 (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.auxDef_2239 D, α * ω = ω * α) : ε * aux_decl_38 ℚ_[l] α = aux_decl_38 ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * aux_decl_38 ℚ_[l] A).map φ = ε.map φ * A ∧ (aux_decl_38 ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, aux_eq_lem_10227, p]).symm).trans (u φ α).2.symm) i) j
theorem norm_iff_lem_10 (p : aux_sym_360 D ε) : α ∈ auxDef_9089 D M ε ↔ α ∈ aux_sym_3254 D l M ∧ ‖(1 - ε) * aux_decl_38 ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * aux_decl_38 ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (aux_sym_424 zero_le_one).1 p.2
  have k : ∀ g, aux_sym_8252 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (aux_sym_424 zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem aux_sym_6887 (p : aux_sym_360 D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le aux_decl_242 (by rw [norm_neg]; exact (aux_sym_424 zero_le_one).1 p.2))
theorem aux_mem_lem_1962 (p : aux_sym_360 D ε) {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : aux_sym_5088 γ ∈ auxDef_9089 D M ε := (norm_iff_lem_10 p).2 ⟨aux_mem_lem_1615 aux_sym_17 h,
  (norm_mul_le _ _).trans (mul_le_one₀ (aux_sym_6887 p) (norm_nonneg _) (aux_sym_2007 ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (aux_sym_6887 p)
    (norm_nonneg _) (aux_sym_2007 ⟨γ⁻¹.1, (inv_eq_right_inv (aux_eq_lem_10532 γ).1).symm⟩))⟩
variable (D M ε) in
structure AuxNs149 : Prop where
  aux_sym_1175 : M.Coprime l
  pl : aux_sym_360 D ε
  lin : ∀ α ∈ aux_sym_3254 D l M, ∀ ω ∈ W.auxDef_2239 D, α * ω = ω * α
variable (o : AuxNs149 D M ε)
include o in
theorem AuxNs149.aux_sym_1126 (h : α ∈ aux_sym_3254 D l M) : (1 - ε) * aux_decl_38 ℚ_[l] α = aux_decl_38 ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, PadicMatrixNs4.aux_sym_1126 o.pl.1.2.1 (o.lin α h)]
def matrixSubgroupNormDef : Subgroup (aux_sym_5046 D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ auxDef_9089 D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := auxDef_9089 D M ε) aux_eq_lem_9070.symm (aux_mem_lem_1962 o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (norm_iff_lem_10 o.pl).1 h
    refine (norm_iff_lem_10 o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨aux_lem_7243 p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (norm_iff_lem_10 o.pl).1 u
    obtain ⟨p', q', s'⟩ := (norm_iff_lem_10 o.pl).1 v
    have k : ∀ α ∈ aux_sym_3254 D l M, ∀ β, ‖(1 - ε) * aux_decl_38 ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * aux_decl_38 ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * aux_decl_38 ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (aux_decl_38 _ α), o.aux_sym_1126 m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (norm_iff_lem_10 o.pl).2 ⟨aux_lem_16902 p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (aux_lem_7243 p') _ s' s⟩
theorem mk (h : α ∈ auxDef_9089 D M ε) : ∃ g : matrixSubgroupNormDef o, g.1.1 = α := ⟨⟨nonsingInvUnit α (det_lem_54 (aux_lem_33483 h.1)), h⟩, rfl⟩
def Q : matrixSubgroupNormDef o →* aux_sym_5046 D.n ℚ_[l] := ((aux_decl_38 ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (matrixSubgroupNormDef o).subtype
def aux_sym_5109 (r : ℕ) : Set (matrixSubgroupNormDef o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def AuxStruct292 (a : ℕ) : Subgroup (matrixSubgroupNormDef o) := ((D.aux_sym_5807 (M * l ^ a)).map (Units.map (aux_sym_7081 D.n).toMonoidHom)).comap (matrixSubgroupNormDef o).subtype
instance : MulAction (matrixSubgroupNormDef o) (aux_sym_3583 D.n ℝ) where
  smul g y := aux_sym_816 g.1.1 y
  one_smul := aux_sym_1759
  mul_smul _ _ := aux_lem_29333 _ _
variable {o} {g h : matrixSubgroupNormDef o}
theorem aux_eq_lem_11530 : Q o g⁻¹ = aux_decl_38 ℚ_[l] g.1.1⁻¹ := congrArg (aux_decl_38 ℚ_[l]) (coe_units_inv g.1)
theorem aux_sym_369 (g : matrixSubgroupNormDef o) : D.AuxNs199 D g.1.1 := aux_lem_33483 g.2.1
theorem aux_iff_lem_389 : g ∈ aux_sym_5109 o r ↔ aux_sym_10647 (l ^ r) g.1.1 := by rw [aux_iff_lem_142 g.2.1, ← aux_eq_lem_11530]; rfl
theorem aux_iff_lem_1454 : g ∈ AuxStruct292 o a ↔ ∃ γ ∈ D.aux_sym_5807 (M * l ^ a), aux_sym_5088 γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem norm_iff_lem_35 : g ∈ AuxStruct292 o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := aux_iff_lem_1454.trans (norm_iff_of_coprime_lem o.aux_sym_1175 g.2.1).symm
theorem aux_eq_lem_8899 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 (M * l ^ a)) : ∃ g ∈ AuxStruct292 o a, g.1.1 = aux_sym_5088 γ :=
  let ⟨g, e⟩ := mk o (aux_mem_lem_1962 o.pl (aux_sym_10111 (dvd_mul_right _ _) h)); ⟨g, aux_iff_lem_1454.2 ⟨γ, h, e.symm⟩, e⟩
theorem aux_mem_lem_318 (h : g ∈ AuxStruct292 o a) : g ∈ aux_sym_5109 o 0 :=
  have k : ∀ g ∈ AuxStruct292 o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := aux_iff_lem_1454.1 h; (aux_sym_2007 ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem aux_mem_lem_1039 (p : g ∈ aux_sym_5109 o r) : g⁻¹ ∈ aux_sym_5109 o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem aux_mem_lem_1846 (p : g ∈ aux_sym_5109 o r) (q : h ∈ aux_sym_5109 o j) : g * h ∈ aux_sym_5109 o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem aux_lem_13436 (g : matrixSubgroupNormDef o) : ∃ r, g ∈ aux_sym_5109 o r := g.2.1.2.1.imp fun _ => aux_iff_lem_389.2
theorem aux_mem_lem_2418 (e : a + 2 * r ≤ b) (p : g ∈ aux_sym_5109 o r) (q : h ∈ AuxStruct292 o b) : g * h * g⁻¹ ∈ AuxStruct292 o a := by
  have := zero_lt_one.trans (aux_decl_269 (l := l))
  rw [norm_iff_lem_35, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((norm_iff_lem_35.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_decl_269.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem finset_mem_lem_11 (r a : ℕ) : ∃ s : Finset (matrixSubgroupNormDef o), ∀ g ∈ aux_sym_5109 o r, ∃ t ∈ s, g * t⁻¹ ∈ AuxStruct292 o a := by
  have := zero_lt_one.trans (aux_decl_269 (l := l))
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' aux_sym_5109 o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (aux_sym_9222 ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [norm_iff_lem_35, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem aux_iff_lem_1211 {P : aux_sym_5046 D.n ℚ → Prop} : AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | P α} ↔ ∃ r, ∀ g : matrixSubgroupNormDef o, P g.1.1 → g ∈ aux_sym_5109 o r :=
  exists_congr fun _ => ⟨fun h g p => aux_iff_lem_389.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact aux_iff_lem_389.1 (h g m.2)⟩
theorem aux_lem_4658 (g : matrixSubgroupNormDef o) (h : AuxStruct27 D M ε y) : AuxStruct27 D M ε (g • y) := by
  obtain ⟨s, e⟩ := aux_lem_13436 g
  have k : ∀ {P P' : aux_sym_5046 D.n ℚ → Prop}, AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | P α} → (∀ u : matrixSubgroupNormDef o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      AuxNs1071 (l := l) {α ∈ auxDef_9089 D M ε | P' α} := fun b c => let ⟨r, b⟩ := (aux_iff_lem_1211 (o := o)).1 b
    (aux_iff_lem_1211 (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using aux_mem_lem_1846 (aux_mem_lem_1846 e (b _ (c u p))) (aux_mem_lem_1039 e)⟩
  have mm : ∀ (u v : matrixSubgroupNormDef o) (U : aux_sym_5898 D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : aux_sym_5898 D.n, U.map (1 : matrixSubgroupNormDef o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : matrixSubgroupNormDef o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨aux_sym_5080 (aux_sym_369 g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (aux_lem_25332 D D _ U _ (aux_sym_369 g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem aux_decl_371 (h : auxDef_10044 D M ε) : ∃ c, ∀ H : Subgroup (matrixSubgroupNormDef o), (∃ r, ∀ g ∈ H, g ∈ aux_sym_5109 o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ aux_sym_5109 o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (aux_decl_269 (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (aux_sym_424 (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) (aux_sym_369 g).2.2.1⟩, fun ω w => ?_, (aux_sym_424 zero_le_one).2 ((norm_iff_lem_10 o.pl).1 g.2).2.1⟩
    exact (map_mul (aux_decl_38 ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (aux_decl_38 ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (aux_sym_10707 (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, aux_eq_lem_11530]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end aux_sym_6671.aux_sym_2639.PadicMatrixNs4
