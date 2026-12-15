import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs2194
open ArtinGaloisNs1868.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem core_arithmetic_mem_lem_928 (p : Prop) : IsMatrixLinearExistsPred4 fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem abs_mem_lem_234 (a : K) : IsMatrixLinearExistsPred4 fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem core_arithmetic_eq_lem_13660 (h : IsMatrixLinearExistsPred4 P) (e : ∀ R, P' R ↔ P R) : IsMatrixLinearExistsPred4 P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem core_arithmetic_eq_lem_12812 (h : IsMatrixLinearExistsPred4 P) (h' : IsMatrixLinearExistsPred4 P') : IsMatrixLinearExistsPred4 fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem core_arithmetic_exists_lem_964 {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, IsMatrixLinearExistsPred4 (P i)) : IsMatrixLinearExistsPred4 fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem core_arithmetic_mem_lem_158 {p : Prop} (h : p → IsMatrixLinearExistsPred4 P) : IsMatrixLinearExistsPred4 fun R => p → P R := by
  by_cases e : p
  · exact core_arithmetic_eq_lem_13660 (h e) (by simp [e])
  · exact core_arithmetic_eq_lem_13660 (core_arithmetic_mem_lem_928 True) (by simp [e])

theorem core_arithmetic_mem_lem_230 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, IsMatrixLinearExistsPred4 (P i)) :
    IsMatrixLinearExistsPred4 fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact core_arithmetic_eq_lem_13660 (core_arithmetic_mem_lem_928 True) (by simp)
  | insert i T _ ih => exact core_arithmetic_eq_lem_13660 (core_arithmetic_eq_lem_12812 (h i) ih) (by simp)

theorem core_arithmetic_eq_lem_20986 {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, IsMatrixLinearExistsPred4 (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : IsMatrixLinearExistsPred4 fun R => ∀ i, P i R :=
  core_arithmetic_eq_lem_13660 (core_arithmetic_mem_lem_230 T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem core_arithmetic_eq_lem_12528 {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, IsMatrixLinearExistsPred4 (P i)) :
    IsMatrixLinearExistsPred4 fun R => ∀ i, P i R := core_arithmetic_eq_lem_20986 Finset.univ h (by simp)

theorem core_arithmetic_exists_lem_676 (s : Set L) (y : L) : IsMatrixLinearExistsPred4 fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => core_arithmetic_iff_lem_466 (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => witt_subspace_mem_lem_370 hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem artin_galois_mem_lem_652 (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem supp_coeff_mem_lem (φ y : L) : IsMatrixLinearExistsPred4 fun R : Subring K => y ∈ tendsto_eq_lem_112 R φ :=
  core_arithmetic_eq_lem_13660 (core_arithmetic_exists_lem_964 fun p : L[X] => core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (core_arithmetic_eq_lem_20986 p.support (fun i => core_arithmetic_exists_lem_676 {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => core_arithmetic_iff_lem_894.trans (artin_galois_mem_lem_652 _ _)

theorem core_arithmetic_eq_lem_24670 (s : Set L) (y : L) : IsMatrixLinearExistsPred4 fun R : Subring K => IsMatrixLinearNeZeroPred60 (gen R s) y :=
  core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (core_arithmetic_eq_lem_12812 (core_arithmetic_exists_lem_676 _ _) (core_arithmetic_exists_lem_676 _ _))

theorem coeff_mem_lem_62 (y : K) : IsMatrixLinearExistsPred4 fun R : Subring K => IsMatrixLinearNeZeroPred60 R y :=
  core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (core_arithmetic_eq_lem_12812 (abs_mem_lem_234 _) (abs_mem_lem_234 _))

theorem mvpoly_poly_supp_ne_zero_lem (p : K[X][Y]) : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  core_arithmetic_eq_lem_20986 p.support (fun i => core_arithmetic_eq_lem_20986 (p.coeff i).support (fun _ => abs_mem_lem_234 _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem core_arithmetic_eq_lem_10100 {n : ℕ} (e : Fin n → L) (y : L) : IsMatrixLinearExistsPred4 fun R : Subring K => ArtinGaloisNs544 R e y :=
  core_arithmetic_exists_lem_964 fun _ => core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_12528 fun _ => abs_mem_lem_234 _) (core_arithmetic_mem_lem_928 _)

theorem matrix_linear_eq_lem_8706 (h : IsMatrixLinearExistsPred4 P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : IsMatrixLinearExistsPred4 P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → CoreArithmeticNs226 K L)

theorem coeff_mem_lem_236 (c : ComplexAnalyticNs64 K L m) : IsMatrixLinearExistsPred4 fun R : Subring K => c.CoreArithmeticNs3170 R Q := by
  have h1 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    core_arithmetic_eq_lem_13660 (core_arithmetic_eq_lem_12812 (mvpoly_poly_supp_ne_zero_lem c.G) (mvpoly_poly_supp_ne_zero_lem c.h)) (by simp [forall_and])
  have h2 : IsMatrixLinearExistsPred4 fun R : Subring K =>
      ∃ p ∈ ({mvpoly_poly_tot_deg_le_lem c.G, derivative c.G, deriv_sum_eq_of_diff_lem_2 c.G} : Set K[X][Y]), IsMatrixLinearNeZeroPred60 (c.ring R) (c.val p) :=
    core_arithmetic_exists_lem_964 fun _ => core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (core_arithmetic_eq_lem_24670 _ _)
  have h3 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ j, c.core_arithmetic_eq_lem_14220 = some j → IsMatrixLinearNeZeroPred60 (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.coeff_tot_deg_le_of_abs_lem Q ∈ c.ring R :=
    core_arithmetic_eq_lem_12528 fun j => core_arithmetic_mem_lem_158 fun _ => core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_24670 _ _) (core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_20986 {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => core_arithmetic_mem_lem_158 fun _ => core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (abs_mem_lem_234 _)) fun y hy _ h => absurd (by simpa using h) hy)
      (core_arithmetic_exists_lem_676 _ _))
  exact matrix_linear_eq_lem_8706 (core_arithmetic_eq_lem_12812 h1 (core_arithmetic_eq_lem_12812 h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem core_arithmetic_eq_lem_3054 (d : Derivation K L L) (k : ℕ) (Δ : SchemesCurvesNs262 K L m) :
    IsMatrixLinearExistsPred4 fun R : Subring K => Δ.CoreArithmeticNs3170 R Q d k := by
  have h1 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ b, ArtinGaloisNs544 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_10100 _ _) (core_arithmetic_exists_lem_676 _ _)
  have h2 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ tendsto_eq_lem_112 R (Δ.φ b) :=
    core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_eq_lem_12528 fun _ => supp_coeff_mem_lem _ _
  have h3 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.φ = Δ.φ b ∧ c.CoreArithmeticNs3170 R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ IsMatrixLinearNeZeroPred60 (c.ring R) (Δ.u b / c.log_eq_lem_2 Q d ^ k) :=
    core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_mem_lem_230 _ fun c => core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (core_arithmetic_eq_lem_12812 (coeff_mem_lem_236 Q c) (core_arithmetic_eq_lem_12812 (core_arithmetic_exists_lem_676 _ _)
      (core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_exists_lem_676 _ _) (core_arithmetic_eq_lem_24670 _ _))))
  have h4 : IsMatrixLinearExistsPred4 fun R : Subring K => ∀ b, ∃ β : ComplexAnalyticNs64 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, β c * c.val c.h = 1 := by
    refine core_arithmetic_eq_lem_12528 fun b => core_arithmetic_eq_lem_13660 (core_arithmetic_exists_lem_964 fun β : ComplexAnalyticNs64 K L m → L => core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_230 (Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b)
      fun c => core_arithmetic_exists_lem_676 (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (core_arithmetic_mem_lem_928 (∑ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine matrix_linear_eq_lem_8706 (core_arithmetic_eq_lem_12812 h1 (core_arithmetic_eq_lem_12812 h2 (core_arithmetic_eq_lem_12812 h3 (core_arithmetic_eq_lem_12812 h4 (core_arithmetic_eq_lem_12812 ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.artin_galois_eq_lem_7100, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_exists_lem_964 fun _ => core_arithmetic_exists_lem_964 fun _ => core_arithmetic_exists_lem_964 fun _ =>
      core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_exists_lem_676 _ _) (core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (coeff_mem_lem_62 _))
  · exact core_arithmetic_exists_lem_964 fun _ => core_arithmetic_exists_lem_964 fun _ => core_arithmetic_exists_lem_964 fun _ =>
      core_arithmetic_eq_lem_12812 (core_arithmetic_eq_lem_12528 fun _ => core_arithmetic_exists_lem_676 _ _) (core_arithmetic_eq_lem_12812 (core_arithmetic_mem_lem_928 _) (coeff_mem_lem_62 _))

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs2194
