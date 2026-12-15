import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphLtPart2

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem CoreArithmeticNs212.core_arithmetic_iff_lem_812 {p : ℕ} (S : CoreArithmeticNs212 p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.polynomial_rings_lt_lem_158 g ≤ S.polynomial_rings_lt_lem_158 h :=
  not_lt.1 fun c => absurd H (not_le.2 (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d c))

theorem core_arithmetic_iff_lem_402 {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = norm_le_lem w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem core_arithmetic_exists_lem_818 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = norm_le_lem w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem core_arithmetic_eq_lem_16134 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : CoreArithmeticNs212 2 K F D) (hm : ¬ ConvexMeasureNs1152 u S) {i : Fin 4}
    (hi : S.polynomial_rings_lt_lem_158 (u i) = norm_le_lem S.polynomial_rings_lt_lem_158 u) (d : S.Dir) : S.w d (u i) = norm_le_lem (S.w d) u := by
  refine core_arithmetic_iff_lem_402.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.polynomial_rings_lt_lem_158 (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.polynomial_rings_lt_lem_158 (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact core_arithmetic_iff_lem_402.1 hi j
  have h1 : S.polynomial_rings_lt_lem_158 (algebraMap K F c) ≤ 1 := by
    simpa using S.polynomial_rings_lt_lem_158.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [artin_galois_le_of_val_lem (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.prop_fld_810] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem CombinatoricsGraphNs340.core_arithmetic_exists_lem_1016 {u : Fin 4 → F} {B : Set F} (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (s : CoreArithmeticOneNs D u)
    (hB : ArtinGaloisStruct12 u ⊆ B) : ∃ x, ConvexMeasureNs1152 u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_818 (C.S C.root).polynomial_rings_lt_lem_158 u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.MatrixLinearNs2798 (fun x => (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u) (fun e e' he hx => core_arithmetic_iff_lem_402.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (combinatorics_graph_mem_lem_190 (by norm_num) (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u j))
      (List.mem_append_left _ (combinatorics_graph_mem_lem_4 D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ _ (this.1 (core_arithmetic_iff_lem_402.1 (core_arithmetic_eq_lem_16134 s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (core_arithmetic_iff_lem_402.1 (core_arithmetic_eq_lem_16134 s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.core_arithmetic_exists_lem_1016
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem CombinatoricsGraphNs340.discr_finrank_dvd_lem {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (coreArithmeticDef_324 : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.IsSumPrimeExistsPred2 x → P ⟨x, d⟩ → k ∣ IsPolynomialRingsIffPred48 ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (coreArithmeticDef_324 _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : IsPolynomialRingsIffPred48 ((C.S y).w d' g) = -IsPolynomialRingsIffPred48 ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => IsPolynomialRingsIffPred48 ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.IsSumPrimeExistsPred2 y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end Arithmetic2.LevelSeven
