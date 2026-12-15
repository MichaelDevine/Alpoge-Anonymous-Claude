import Proofs.CoreArithmetic.MatrixLinearNs2CoreArithmeticExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.MatrixLinearNs2
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R] {Λ : ArtinGaloisFramesNs l} {A : Subring R} {Ψ h_step_hyp_19362 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : CoreArithmeticNs1920 n R}

variable (H A) in
def ArtinGaloisJoinNs (Q : Fin n → R → Prop) (N : ℕ) (g : CoreArithmeticNs1920 n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem ArtinGaloisJoinNs.mono (h : ArtinGaloisJoinNs H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : ArtinGaloisJoinNs H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem ArtinGaloisJoinNs.tor (h : g ∈ T H A) : ArtinGaloisJoinNs H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem ArtinGaloisJoinNs.F {a : IsPolynomialRingsEqPred490 n R} (h : ∀ i ∈ s, Q i (a i)) : ArtinGaloisJoinNs H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem core_arithmetic_eq_lem_3004 (u : Fin l → Rˣ) (s : List (Fin n × R)) : artin_galois_eq_lem_1714 H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (complex_analytic_eq_lem_4 u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * artin_galois_eq_lem_1714 H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, matrix_linear_eq_lem_13710, mul_assoc, ih, mul_assoc]
theorem ArtinGaloisJoinNs.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : ArtinGaloisJoinNs H A Q N g) (h' : ArtinGaloisJoinNs H A Q N' g') : ArtinGaloisJoinNs H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := coeff_iff_lem_50.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (complex_analytic_eq_lem_4 u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (matrix_linear_mem_lem_1000 d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (artin_galois_eq_lem_1714 H u), core_arithmetic_eq_lem_3004, mul_assoc, mul_assoc]
variable (H A) in
def CoreArithmeticNs3418 (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem matrix_eq_zero_lem_4 {S} (i) (a : R) : ∀ r ∈ A, CoreArithmeticNs3418 H A S i a → CoreArithmeticNs3418 H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem ArtinGaloisJoinNs.G (h : ArtinGaloisJoinNs H A (CoreArithmeticNs3418 H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (matrix_linear_ne_zero_lem_222 c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact matrix_linear_le_lem_2054 (b p r).1 (b p r).2.1 (b p r).2.2
theorem matrix_linear_eq_zero_lem_982 (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem core_arithmetic_eq_zero_lem_670 (γ' : ArtinGaloisNs636 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ convex_measure_le_lem_54 Λ ν 0) (h : g ∈ CoreArithmeticNs3786 H Λ A ν) :
    ∃ a : IsPolynomialRingsEqPred490 n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (matrix_eq_lem_1388 A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs ((core_arithmetic_iff_lem_422 γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => matrix_eq_lem_446 _ γ'.two i _)
theorem ArtinGaloisJoinNs.CoreArithmeticNs3786 (γ' : ArtinGaloisNs636 H A) (h : g ∈ CoreArithmeticNs3786 H Λ A ν) (k : ∀ i, H.wt i ∈ convex_measure_le_lem_54 Λ ν 0 → ∀ a ∈ A, Q i a) : ArtinGaloisJoinNs H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := core_arithmetic_eq_zero_lem_670 γ' nd hs h
  exact (ArtinGaloisJoinNs.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem AbsStruct94 {ω : InjTypeclass l} (h : ω ∈ coreArithmeticDef_392 H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), CoreArithmeticNs654 H A →
    ∃ (g : CoreArithmeticNs1920 n R) (w : coreArithmeticDef_664 l), CombinatoricsGraphNs4 H w g ∧ (∀ v, w v = ω v) ∧ ArtinGaloisJoinNs H A (CoreArithmeticNs3418 H A {i | H.wt i ∈ Λ}) N g := by
  unfold coreArithmeticDef_392 at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := matrix_linear_exists_lem_420 (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.artin_galois_exists_lem_268 i j hi c.matrix_linear_eq_lem_3368
    obtain ⟨b, p, q⟩ := γ.core_arithmetic_exists_lem_608 c (by rwa [c.matrix_linear_eq_lem_6890, ← c'.matrix_linear_eq_lem_6890])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : CoreArithmeticNs3418 H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : CoreArithmeticNs3418 H A {i | H.wt i ∈ Λ} j b := ⟨matrix_linear_ne_zero_lem_768 c.matrix_linear_eq_lem_3368 hi, artin_galois_mem_lem_760 c.matrix_linear_eq_lem_3368 h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, core_arithmetic_eq_lem_3398 (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := b R A γ
    exact ⟨_, _, a1.mul mvpoly_poly_eq_lem_1986, fun v => by rw [AddEquiv.trans_apply, a2, polynomial_rings_eq_lem_4406]; rfl, a3.mul matrix_eq_zero_lem_4 polynomial_rings_eq_lem_3516⟩
variable (H) in
theorem IsCombinatoricsGraphIffPred16 : ∃ N, ∀ (Λ : ArtinGaloisFramesNs l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), CoreArithmeticNs654 H A → ∀ g ∈ CombinatoricsGraphNs300 H Λ A,
    ArtinGaloisJoinNs H A (CoreArithmeticNs3418 H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), CoreArithmeticNs654 H A →
    ∃ (g : CoreArithmeticNs1920 n R) (w : coreArithmeticDef_664 l), CombinatoricsGraphNs4 H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ ArtinGaloisJoinNs H A (CoreArithmeticNs3418 H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.toArtinGaloisNs636 a
  obtain ⟨WittSubspaceWeightNs10, h1⟩ := AbsStruct94 c
  obtain ⟨matrixLinearDef_936, polynomial_rings_lt_lem_158, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨WittSubspaceWeightNs10, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.coreArithmeticDef_68 γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul matrix_eq_zero_lem_4 (.tor t1)).mono (hN _) fun _ _ => id
theorem core_arithmetic_eq_lem_20074 (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : IsPolynomialRingsEqPred490 n R) :
    H.tensorPower ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.tensorPower ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, matrix_linear_eq_zero_lem_672, mul_assoc, ih, mul_assoc]
theorem core_arithmetic_mem_lem_724 (γ : ArtinGaloisNs636 H R) (γ' : ArtinGaloisNs636 H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ convex_measure_le_lem_54 Λ ν 0) {a : IsPolynomialRingsEqPred490 n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.matrix_linear_exists_lem_102 (core_arithmetic_iff_lem_22 Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_eq_zero_lem_670 γ' nd hs (matrix_exists_lem_296 γ γ' ((core_arithmetic_iff_lem_422 γ).2 p) e)
  rw [(γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) nd hs p).unique ⟨h, rfl⟩ polynomial_rings_eq_lem_4406]
  exact mvpoly_poly_eq_lem_1986 i

theorem core_arithmetic_eq_lem_12114 (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) : IsMatrixLinearExistsPred376 := fun n l H σ => by
  obtain ⟨c, hc⟩ := finrank_submodule_le_lem_28 matrix_linear_mem_of_mvpoly_poly_lem_134 σ
  obtain ⟨N, hN⟩ := IsCombinatoricsGraphIffPred16 H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.tensor_liouville_prop_lem_2
  have γ := (γ'.map O.toSubring.subtype).toArtinGaloisNs636
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → ArtinGaloisJoinNs H O.toSubring (CoreArithmeticNs3418 H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, polynomial_rings_le_lem_1128, v', polynomial_rings_le_lem_1056, rfl⟩ := γ'.core_arithmetic_exists_lem_40 (b Λ) (core_arithmetic_eq_lem_14434 σ) (core_arithmetic_eq_lem_14434 σ) hg
    have p : ∀ {ν g}, g ∈ CoreArithmeticNs3786 H Λ O.toSubring ν → ArtinGaloisJoinNs H O.toSubring (CoreArithmeticNs3418 H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .CoreArithmeticNs3786 γ'.toArtinGaloisNs636 h fun i p a q => ⟨matrix_linear_ne_zero_lem_148 p, p.1, q⟩
    exact ((p a1).mul matrix_eq_zero_lem_4 (hN Λ K _ γ' s a2)).mul matrix_eq_zero_lem_4 (((p a3).mul matrix_eq_zero_lem_4 (.tor polynomial_rings_le_lem_1128)).mul matrix_eq_zero_lem_4 (p polynomial_rings_le_lem_1056))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show ArtinGaloisJoinNs H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have injDef_100 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.matrix_linear_eq_of_matrix_lem_4 (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (matrix_linear_mem_lem_2114 γ'.two h s t) r1
    rw [ArtinGaloisNs1828.tensorPower, ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      artin_galois_iff_lem_796 hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := combinatorics_graph_eq_lem_540 (H := H) ν ϖ
  have submoduleDef_176 : ∀ v ∈ polynomial_rings_eq_lem_776 Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (core_arithmetic_iff_lem_902.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ convex_measure_le_lem_54 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : CoreArithmeticNs286 H Λ O.toSubring (m * (u' * H.tensorPower ν ϖ)) (H.tensorPower ν ϖ) :=
    ((zmodZmodDef_258 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, matrix_linear_le_lem_906 inf_le_left a2, matrix_exists_lem_138 a2 submoduleDef_176 ϖ⟩
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := ((h1.symm γ).mul (H.tensorPower (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := core_arithmetic_eq_zero_lem_670 γ'.toArtinGaloisNs636 nd hs a1
  rw [core_arithmetic_eq_lem_20074, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at linear_recurrence_eq_lem_372
  have core_arithmetic_ne_zero_lem_70 := core_arithmetic_mem_lem_724 γ γ'.toArtinGaloisNs636 nd hs (fun i q => by rw [p2 i q, mul_zero]) (linear_recurrence_eq_lem_372 ▸ matrix_linear_mem_lem_2114 γ'.two linear_recurrence_eq_lem_844)
  refine ((((ArtinGaloisJoinNs.F fun i q => ⟨matrix_linear_ne_zero_lem_148 ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ core_arithmetic_ne_zero_lem_70 i⟩).mono e fun _ _ => id).mul injDef_100
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (core_arithmetic_iff_lem_902.1 q.2.1).1, q.2.2, mul_mem (core_arithmetic_iff_lem_958 hϖ (by rw [submoduleDef_176 _ q.2.1]; omega)) q.2.2⟩)).mul injDef_100
    (.CoreArithmeticNs3786 γ'.toArtinGaloisNs636 a3 fun i p a q => ⟨matrix_linear_ne_zero_lem_148 p, p.1, q, mul_mem (core_arithmetic_iff_lem_958 hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end PureShimura.MatrixLinearNs1452.MatrixLinearNs2
