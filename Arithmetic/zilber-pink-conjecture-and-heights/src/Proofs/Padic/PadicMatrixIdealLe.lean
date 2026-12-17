import Proofs.Matrix.MatrixPrimeFinset4
import Proofs.Polynomial.PolyMatrixFinrankLe10
import Proofs.Valuation.ValuationPadicMatrix
import Proofs.Padic.PadicMatrixZmodIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs34 Eqv aux_sym_3395 aux_sym_10647)
variable {p n m N N' M : ℕ} {a b : aux_sym_5046 n (aux_sym_1633 p)} {q : auxDef_9580 p} {r : ℝ}

theorem aux_lem_314 (h : m ≠ 0) : ∀ x : aux_sym_1633 p, (∀ q, ‖x q‖ ≤ 1) → ∃ z : ℤ, ∀ q : auxDef_9580 p, ‖(z : ℚ_[q.1.1]) - x q‖ ≤ ‖(m : ℚ_[q.1.1])‖ := by
  have i : ∀ (z : ℤ) (x : aux_sym_1633 p) (q : auxDef_9580 p), ‖x q‖ ≤ 1 → ‖(z : ℚ_[q.1.1]) - x q‖ ≤ 1 := fun z x q h => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_intCast_le_one _ _) ((norm_neg _).trans_le h))
  induction m using induction_on_primes with
  | zero => exact (h rfl).elim
  | one => exact fun x h => ⟨0, fun q => (i 0 x q (h q)).trans_eq (by rw [Nat.cast_one, norm_one])⟩
  | prime_mul l m hl ih =>
    intro x hx
    have o := fun q : auxDef_9580 p => K.aux_sym_3122 q (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
    obtain ⟨z, hz⟩ := ih (right_ne_zero_of_mul h) x hx
    obtain ⟨y, hy, aux_sym_2778⟩ : ∃ y : aux_sym_1633 p, (∀ q, x q = z + m * y q) ∧ ∀ q, ‖y q‖ ≤ 1 := ⟨fun q => (x q - z) / m, fun q => by
      rw [mul_div_cancel₀ _ (norm_pos_iff.1 (o q)), add_sub_cancel], fun q => by
      rw [norm_div, div_le_one (o q), norm_sub_rev]; exact hz q⟩
    obtain ⟨z', hz'⟩ : ∃ z' : ℤ, ∀ q : auxDef_9580 p, q.1.1 = l → ‖(z' : ℚ_[q.1.1]) - y q‖ ≤ ‖(l : ℚ_[q.1.1])‖ := by
      by_cases c : ∃ q : auxDef_9580 p, q.1.1 = l
      · obtain ⟨q, rfl⟩ := c
        obtain ⟨z', e⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨y q, aux_sym_2778 q⟩ : ℤ_[q.1.1]) (K.aux_sym_3122 q hl.pos)
        refine ⟨z', fun q' c => ?_⟩
        obtain rfl : q' = q := Subtype.ext (Subtype.ext c)
        exact ((dist_eq_norm' _ _).symm.trans_lt e).le
      · exact ⟨0, fun q e => (c ⟨q, e⟩).elim⟩
    refine ⟨z + m * z', fun q => ?_⟩
    rw [hy, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_add_left_eq_sub, ← mul_sub, Nat.cast_mul, norm_mul, norm_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases c : q.1.1 = l
    exacts [hz' q c, (i z' y q (aux_sym_2778 q)).trans_eq (aux_sym_10535 hl ⟨q.1, c⟩).symm]
theorem aux_exists_lem_20 (h : m ≠ 0) (u : normDef_41 1 a 0) : ∃ A : aux_sym_5046 n ℤ, normDef_41 m (aux_sym_4055 p (aux_sym_3395 A)) a := by
  choose z hz using fun i j => aux_lem_314 h (a i j) fun q => aux_iff_lem_186.1 u q i j
  exact ⟨.of z, fun i j q => (congrArg (fun x => ‖x - a i j q‖) (Rat.cast_intCast _)).trans_le (hz i j q)⟩
theorem aux_lem_1067 (hp : p.Prime) {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 M A B) : normDef_41 M (aux_sym_4055 p (aux_sym_3395 A)) (aux_sym_4055 p (aux_sym_3395 B)) := by
  choose Z aux_sym_5944 using h
  refine of_prime_lem_86 hp ⟨0, .of Z, Matrix.ext fun i j => ?_⟩
  simpa [aux_sym_3395] using congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 i j)
theorem aux_sym_8780 (h : 0 < N) : aux_sym_2031 q (‖(N : ℚ_[q.1.1])‖ * r) ((N : aux_sym_1633 p) • a) ↔ aux_sym_2031 q r a := forall₂_congr fun i j =>
  (iff_of_eq (congrArg (· ≤ _) (norm_mul (N : ℚ_[q.1.1]) (a i j q)))).trans (mul_le_mul_iff_right₀ (K.aux_sym_3122 q h))
theorem aux_lem_16691 (e : a = b) (h : aux_sym_2031 q r b) : aux_sym_2031 q r a := e ▸ h
theorem aux_lem_23233 (h : AuxNs3969 N a) (h' : AuxNs3969 N' b) : AuxNs3969 (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  aux_iff_lem_186.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 h.2.2.1 q).aux_lem_3202 (aux_iff_lem_186.1 h'.2.2.1 q),
  aux_iff_lem_186.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (aux_iff_lem_186.1 h'.2.2.2 q).aux_lem_3202 (aux_iff_lem_186.1 h.2.2.2 q)⟩
abbrev U (n p : ℕ) := (aux_sym_5046 n (aux_sym_1633 p))ˣ
def aux_sym_574 (N : ℕ) (u : U n p) : Prop := AuxNs3969 N u.1
variable {g u x y : U n p}
theorem aux_decl_359 : aux_sym_574 N u ↔ 0 < N ∧ ∀ q, aux_sym_2031 q 1 ((N : aux_sym_1633 p) • u.1) ∧ aux_sym_2031 q 1 ((N : aux_sym_1633 p) • u⁻¹.1) := by
  simp only [aux_sym_574, AuxNs3969, aux_iff_lem_186, u.isUnit, true_and, coe_units_inv, forall_and]
theorem aux_sym_5111 : aux_sym_574 1 u ↔ ∀ q, aux_sym_2031 q 1 u.1 ∧ aux_sym_2031 q 1 u⁻¹.1 := by simp only [aux_decl_359, one_pos, true_and, Nat.cast_one, one_smul]
theorem aux_sym_574.mul (h : aux_sym_574 N x) (h' : aux_sym_574 N' y) : aux_sym_574 (N * N') (x * y) := aux_lem_23233 h h'
theorem aux_sym_574.aux_decl_130 (h : aux_sym_574 N x) : aux_sym_574 N x⁻¹ := aux_decl_359.2 ⟨h.1, fun q => ((aux_decl_359.1 h).2 q).symm⟩
theorem aux_sym_574.aux_decl_157 (h : aux_sym_574 N x) (e : x = y) (e' : N = N' := by ring) : aux_sym_574 N' y := e ▸ e' ▸ h
variable (p) in
def aux_sym_7971 : (aux_sym_5046 n ℚ)ˣ →* U n p := Units.map (aux_sym_7115 p).mapMatrix.toMonoidHom
theorem aux_lem_9509 {α : aux_sym_5046 n ℚ} (h : ∃ A, aux_sym_3395 A = (N : ℚ) • α) : aux_sym_2031 q 1 ((N : aux_sym_1633 p) • aux_sym_4055 p α) :=
  let ⟨A, e⟩ := h; aux_eq_lem_9471 (p := p) N α ▸ e ▸ aux_lem_23385 A
theorem aux_lem_11155 {α : (aux_sym_5046 n ℚ)ˣ} (h : aux_sym_10647 N α.1) : aux_sym_574 N (aux_sym_7971 p α) := let ⟨a, _, A, B, c, d⟩ := h
  aux_decl_359.2 ⟨a, fun _ => ⟨aux_lem_9509 ⟨A, c⟩, aux_lem_9509 (α := α⁻¹.1) ⟨B, coe_units_inv α ▸ d⟩⟩⟩
theorem aux_sym_10647.aux_sym_303 {α : aux_sym_5046 n ℚ} (h : aux_sym_10647 N α) : IsUnit α := (isUnit_iff_isUnit_det _).2 h.2.1.isUnit
theorem of_norm_lem_36 (h : aux_sym_574 N g) (c : aux_sym_2031 q ‖((N ^ 2 : ℕ) : ℚ_[q.1.1])‖ (a - b)) (i : aux_sym_2031 q 1 (g⁻¹.1 * b * g.1)) : aux_sym_2031 q 1 (g⁻¹.1 * a * g.1) := by
  refine aux_sym_2031.aux_lem_16179 ((aux_sym_8780 (pow_pos h.1 2)).1 ?_) le_rfl i
  have := (((aux_decl_359.1 h).2 q).2.mul c one_pos.le (norm_nonneg _)).mul ((aux_decl_359.1 h).2 q).1 (by positivity) one_pos.le
  rwa [one_mul, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, ← pow_two, mul_sub, sub_mul] at this
theorem aux_lem_1182 (h : aux_sym_574 N g) (c : normDef_41 (N ^ 2) x.1 1) (q) : aux_sym_2031 q 1 (g⁻¹ * x * g).1 :=
  of_norm_lem_36 h (aux_sym_2605.1 c q) (by rw [mul_one, g.inv_mul]; exact aux_lem_23791)
theorem aux_sym_10745 (h : aux_sym_574 N x) (c : ∀ q : auxDef_9580 p, aux_sym_2031 q ‖((N * (N * M) : ℕ) : ℚ_[q.1.1])‖ ((N : aux_sym_1633 p) • y.1 - (N : aux_sym_1633 p) • x.1)) :
    normDef_41 M (x⁻¹ * y).1 1 := aux_sym_2605.2 fun q => (aux_sym_8780 h.1).1 ((aux_sym_8780 h.1).1 (by
  have := ((aux_decl_359.1 h).2 q).2.mul (c q) one_pos.le (norm_nonneg _)
  rwa [one_mul, ← smul_sub, smul_mul_assoc, mul_smul_comm, mul_sub, x.inv_mul, Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul] at this))
theorem exp (hp : p.Prime) (h : ∀ j, aux_sym_574 N (u ^ j)) (m0 : 0 < M) : ∃ m, normDef_41 M (u ^ (m + 1)).1 1 ∧ normDef_41 M (u ^ (m + 1))⁻¹.1 1 := by
  haveI : NeZero (N * (N * M)) := ⟨(mul_pos (h 0).1 (mul_pos (h 0).1 m0)).ne'⟩
  choose A hA using fun j => aux_exists_lem_20 (NeZero.ne (N * (N * M))) (h j).2.2.1
  obtain ⟨i, j, ne, c⟩ := Finite.exists_ne_map_eq_of_infinite fun j => (A j).map (Int.cast : ℤ → ZMod (N * (N * M)))
  wlog l : i < j generalizing i j
  · exact this j i ne.symm c.symm (ne.lt_or_gt.resolve_left l)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
  have := fun q => ((aux_sym_2605.1 (hA _) q).symm.trans (aux_sym_2605.1 (aux_lem_1067 hp fun a b =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ c a b)) q)).trans (aux_sym_2605.1 (hA i) q)
  exact ⟨m, (by group : (u ^ i)⁻¹ * u ^ (i + m + 1) = u ^ (m + 1)) ▸ aux_sym_10745 (h i) this,
    (by group : (u ^ (i + m + 1))⁻¹ * u ^ i = (u ^ (m + 1))⁻¹) ▸ aux_sym_10745 (h _) fun q => (this q).symm⟩
theorem aux_sym_574.pow (h : aux_sym_574 1 u) (j : ℕ) : aux_sym_574 1 (u ^ j) := aux_sym_574.aux_decl_157 (N := 1 ^ j) (x := u ^ j) (AuxNs3969.pow h j) rfl (one_pow j)
theorem aux_lem_67 {G : Type} [Group G] (g u : G) (m : ℕ) : (g⁻¹ * u * g) ^ m = g⁻¹ * u ^ m * g := by
  simpa using conj_pow (i := m) (a := g⁻¹) (b := u)
theorem of_prime_lem_153 (hp : p.Prime) (h : aux_sym_574 N g) (h' : aux_sym_574 1 u) (c : ∀ q, aux_sym_2031 q 1 (g⁻¹ * u * g).1) : aux_sym_574 1 (g⁻¹ * u * g) := aux_sym_5111.2 fun q => ⟨c q, by
  obtain ⟨m, -, e⟩ := exp hp h'.pow (pow_pos h.1 2)
  rw [show (g⁻¹ * u * g)⁻¹ = (g⁻¹ * u * g) ^ m * (g⁻¹ * (u ^ (m + 1))⁻¹ * g) by rw [aux_lem_67]; group,
    Units.val_mul, Units.val_pow_eq_pow_val]
  exact ((c q).pow m).aux_lem_3202 (aux_lem_1182 h e q)⟩

theorem aux_eq_lem_14141 (aux_sym_7314 : auxDef_6781) (e : Loc p) (h2 : 2 < p) {z : aux_sym_5046 n e.K} (i : e.I z) (s : e.S (z - 1)) (m0 : m ≠ 0) (k : z ^ m = 1) : z = 1 := by
  obtain ⟨Z, rfl⟩ : ∃ Z : aux_sym_5046 n e.W, e.W.subtype.mapMatrix Z = z := ⟨.of fun a b => ⟨_, i a b⟩, rfl⟩
  obtain ⟨⟨-, h, hm⟩, pd, -⟩ := aux_sym_7314.2 p e
  rw [← map_one e.W.subtype.mapMatrix] at s k ⊢
  rw [← map_sub] at s
  refine congrArg _ (aux_sym_6671.aux_sym_8015.aux_sym_6746 e.v.hp.1 h2 pd.1.ne_zero (hm.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))) m0 Z ?_
    (Matrix.map_injective Subtype.val_injective ((map_pow e.W.subtype.mapMatrix Z m).trans k)))
  rw [← map_one (IsLocalRing.residue e.W).mapMatrix, ← sub_eq_zero, ← map_sub]
  refine Matrix.ext fun a b => (IsLocalRing.residue_eq_zero_iff _).2 fun u => ?_
  obtain ⟨y, hy⟩ := u.exists_right_inv
  have := congrArg (fun x : e.W => e.v.ν x.1.1) hy
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (s a b) ((e.aux_sym_3482 _).1 y.2)).ne this
theorem aux_sym_922 (grp : auxDef_14198) (red : auxDef_12687) (rat : auxDef_4220) (aux_sym_7314 : auxDef_6781) : auxDef_11029 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, rat⟩ := rat D C g aux_sym_10991
  refine ⟨c1 + c2 + aux_sym_10146 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J aux_sym_5952 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have aux_sym_7167 := fun η η' => (r1 _ _ (aux_sym_5952 η)).1 _ _ (aux_sym_5952 η')
  have aux_sym_4350 := fun η : S => (r1 _ _ (aux_sym_5952 η)).2 (h η η.2).2.2.1
  have aux_sym_725 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (aux_sym_5952 _)).1 _ _ (aux_sym_7167 η η').1).2.1 rfl
  let φ : S →* aux_sym_5046 e.s.N e.K := ⟨⟨J, by
    have := (aux_lem_26682 e.hH.1 (aux_sym_4350 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← aux_sym_725, one_mul]⟩, aux_sym_725⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, aux_iff_lem_186.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (aux_sym_2605.1 b q).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) (aux_sym_4350 η).1
  obtain ⟨f, hf⟩ := e.aux_sym_205 e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := aux_eq_lem_14141 aux_sym_7314 e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (aux_sym_4350 _).2.1 (aux_sym_4350 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((aux_sym_7167 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)

end aux_sym_6671.aux_sym_4504.aux_sym_8015
