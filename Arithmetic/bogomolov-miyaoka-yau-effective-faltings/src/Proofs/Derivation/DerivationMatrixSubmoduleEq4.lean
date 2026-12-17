import Proofs.Matrix.MatrixDetLinIndepEq5
import Proofs.IntermediateField.IntermediateFieldAlgHomFilter2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77

open Module AuxNs6291 aux_sym_170 AuxNs96 AuxStruct29

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g s M N : ℕ} {D : AuxNs6173 k K g s M}

theorem sum_eq_lem_784 {I : Type} [Fintype I] {r : ℕ} (x : I → k) (α : I → Fin r → k) (p : Fin r → K) :
    ∑ l, (∑ i, x i • α i) l • p l = ∑ i, x i • ∑ l, α i l • p l := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem AuxNs6173.sum_lem_107 {I J : Type} [Fintype I] [Fintype J] (x y : I → k) (z : J → k) (α α' : I → Fin (dim g 7) → k)
    (γ : J → Fin (dim g 17) → k) : D.aux_decl_357 (∑ i, x i • α i) (∑ i, y i • α' i) (∑ i, z i • γ i) =
      ∑ t : I × I × J, (x t.1 * y t.2.1 * z t.2.2) • D.aux_decl_357 (α t.1) (α' t.2.1) (γ t.2.2) := by
  have h1 (a' c) : D.aux_decl_357 (∑ i, x i • α i) a' c = ∑ i, x i • D.aux_decl_357 (α i) a' c := by
    rw [aux_decl_357, sum_eq_lem_784, map_sum D.X.D (fun i => x i • _), Finset.sum_mul, Finset.mul_sum _ _ (∑ i, a' i • D.p i),
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [aux_decl_357, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h2 (a c) : D.aux_decl_357 a (∑ i, y i • α' i) c = ∑ i, y i • D.aux_decl_357 a (α' i) c := by
    rw [aux_decl_357, sum_eq_lem_784, map_sum D.X.D (fun i => y i • _), Finset.mul_sum _ _ (∑ i, a i • D.p i),
      Finset.sum_mul _ _ (D.X.D _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [aux_decl_357, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc]
  have h3 (a a') : D.aux_decl_357 a a' (∑ i, z i • γ i) = ∑ i, z i • D.aux_decl_357 a a' (γ i) := by
    rw [aux_decl_357, sum_eq_lem_784, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [aux_decl_357, mul_smul_comm]
  rw [h1]
  simp only [h2]
  simp only [h3, Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]

theorem AuxNs6173.aux_eq_lem_15795 (x y z : k) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) :
    D.aux_decl_357 (x • a) (y • a') (z • c) = (x * y * z) • D.aux_decl_357 a a' c := by
  simpa using D.sum_lem_107 (fun _ : Unit => x) (fun _ => y) (fun _ : Unit => z) (fun _ => a) (fun _ => a') fun _ => c

theorem aux_mem_lem_47 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : AuxNs146 X w f) (a : Fin r → k) :
    ∑ i, a i • f i ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (AuxNs146.aux_sym_208 h i)

theorem sum_eq_lem_763 {X : Frame k K} {w r : ℕ} {f : Fin r → K} (h : AuxNs146 X w f) {φ : K} (hφ : φ ∈ X.R w 0) :
    ∃ a : Fin r → k, ∑ i, a i • f i = φ := (Submodule.mem_span_range_iff_exists_fun k).mp (h.2 ▸ hφ)

variable [AuxNs699 k K] (h : D.aux_sym_7050 N) (v : AbsoluteValue k ℝ)
include h

namespace AuxNs6173.aux_sym_7050

theorem aux_ne_zero_lem_974 (aux_sym_6979 : AuxNs395) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) :
    ∃ c, c ≠ 0 ∧ wt v D.aux_sym_10417.b D.aux_sym_10417.ξ w j = v c :=
  ((aux_sym_6979 k K D.X s D.b h.branch N w M D.Q 0 Fin.elim0 h0 (h.aux_sym_3124.mono h1) h.aux_sym_7090 fun i => i.elim0).2.2 v).1 j

theorem aux_sym_1698 (aux_sym_6979 : AuxNs395) {w : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (j : Fin M) : 0 < wt v D.aux_sym_10417.b D.aux_sym_10417.ξ w j := by
  obtain ⟨c, h2, h3⟩ := h.aux_ne_zero_lem_974 v aux_sym_6979 h0 h1 j
  exact h3 ▸ v.pos h2

theorem aux_mem_lem_1230 (re : AuxNs315) (a a' : Fin (dim g 7) → k) (c : Fin (dim g 17) → k) : D.aux_decl_357 a a' c ∈ D.X.R (32 : ℕ) 0 :=
  (re k K D.X s D.b h.branch (2 * 7 + 1) _
    ((re k K D.X s D.b h.branch 7 _ (aux_mem_lem_47 h.p a)).2.1 _ (aux_mem_lem_47 h.p a'))).1 17 _ (aux_mem_lem_47 h.q c)

theorem sum_lem_33 (cl : AuxNs2638) (re : AuxNs315) {w r : ℕ} {f : Fin r → K} (hf : AuxNs146 D.X w f) (a : Fin r → k)
    (j : Fin M) : AuxNs346 (D.Q j) (∑ i, a i • f i) (∑ i, a i * aux_sym_5600 D.Q f i j) ∧
      AuxNs346 (D.Q j) (D.X.D (∑ i, a i • f i)) (∑ i, a i * aux_sym_5600 D.Q (fun i => D.X.D (f i)) i j) := by
  have hj : D.Q j ∈ AuxNs96.aux_sym_7090 D.X D.b N := h.aux_sym_7090 ▸ ⟨j, rfl⟩
  have h1 (i) := (re k K D.X s D.b h.branch w _ (AuxNs146.aux_sym_208 hf i)).2.2.2 _ hj.1 hj.2.1
  simp only [map_sum, Derivation.map_smul]
  exact ⟨AuxNs346.aux_sym_39 cl _ fun i _ => AuxNs346.smul cl ⟨(h1 i).1, rfl⟩ _, AuxNs346.aux_sym_39 cl _ fun i _ => AuxNs346.smul cl ⟨(h1 i).2, rfl⟩ _⟩

theorem aux_lem_3227 (cl : AuxNs2638) (re : AuxNs315) (t : AuxNs2322 g M) (j : Fin M) : AuxNs346 (D.Q j) (D.gen t) (D.aux_sym_10417.row t j) := by
  simp only [aux_sym_2427.row, Matrix.of_apply, sum_eq_of_matrix_lem_7]
  exact (((h.sum_lem_33 cl re h.p _ j).1.mul cl (h.sum_lem_33 cl re h.p _ j).2).aux_sym_60 cl
    ((h.sum_lem_33 cl re h.p _ j).1.mul cl (h.sum_lem_33 cl re h.p _ j).2)).mul cl (h.sum_lem_33 cl re h.q _ j).1

theorem aux_le_lem_3971 (aux_sym_6979 : AuxNs395) (t : AuxNs2322 g M) : 0 ≤ D.aux_sym_10417.aux_sym_631 v t := by
  obtain ⟨_, h1, -⟩ := aux_lem_15232 v D.aux_sym_10417.B (h.aux_ne_zero_lem_974 v aux_sym_6979 (w := 7) (by omega) (by omega)) t.1
  obtain ⟨_, h2, -⟩ := aux_lem_15232 v D.aux_sym_10417.B (h.aux_ne_zero_lem_974 v aux_sym_6979 (w := 7) (by omega) (by omega)) t.2.1
  obtain ⟨_, h3, -⟩ := aux_lem_15232 v D.aux_sym_10417.C (h.aux_ne_zero_lem_974 v aux_sym_6979 (w := 17) (by omega) (by omega)) t.2.2
  rw [aux_sym_2427.aux_sym_631, h1, h2, h3]
  positivity

theorem aux_le_lem_1398 (aux_sym_6979 : AuxNs395) : 0 ≤ D.aux_sym_10417.aux_sym_7269 v :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _)
    (Finset.prod_nonneg fun _ _ => (h.aux_sym_1698 v aux_sym_6979 (by omega) le_rfl _).le))
    (Finset.prod_nonneg fun _ _ => h.aux_le_lem_3971 v aux_sym_6979 _)

variable (cl : AuxNs2638) (re : AuxNs315) (aux_sym_6979 : AuxNs395) (aux_sym_8154 : AuxNs5479)
include cl re aux_sym_6979

theorem aux_le_lem_2273 (aux_sym_6589 : IsNonarchimedean v) {T : Type} [Fintype T] (ι : T → AuxNs2322 g M) (c : Fin (dim g 32) → T → k) {t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ i a, v (c i a) ≤ t * D.aux_sym_10417.aux_sym_631 v (ι a)) :
    detISupProdDef v (aux_sym_5600 D.Q fun i => ∑ a, c i a • D.gen (ι a)) (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 32) ≤ t ^ dim g 32 * D.aux_sym_10417.aux_sym_7269 v := by
  have e : (aux_sym_5600 D.Q fun i => ∑ a, c i a • D.gen (ι a)) = Matrix.of c * D.aux_sym_10417.row.submatrix ι id := by
    ext i j
    exact (AuxNs346.aux_sym_39 cl _ fun a _ => (h.aux_lem_3227 cl re (ι a) j).smul cl _).2
  rw [e]
  exact le_of_matrix_prod_lem v aux_sym_6589 (h.aux_sym_1698 v aux_sym_6979 (by omega) le_rfl) _ _ (fun a => D.aux_sym_10417.aux_sym_631 v (ι a)) ht (h.aux_le_lem_1398 v aux_sym_6979) hc
    fun a => le_ciSup (f := fun a : Fin (dim g 32) → AuxNs2322 g M => detISupProdDef v (D.aux_sym_10417.row.submatrix a id)
      (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 32) * ∏ i, D.aux_sym_10417.aux_sym_631 v (a i)) (Set.finite_range _).bddAbove fun i => ι (a i)

include aux_sym_8154

omit cl re in
theorem AuxNs334 : ∃ ι : Fin (dim g 7) × Fin (dim g 7) × Fin (dim g 17) → AuxNs2322 g M, (∀ t, 0 < D.aux_sym_10417.aux_sym_631 v (ι t)) ∧
    ∀ a a' c, ∃ x : _ → k, D.aux_decl_357 a a' c = ∑ t, x t • D.gen (ι t) ∧ (aux_sym_2804 v D.aux_sym_10417.B (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 7) a ≤ 1 →
      aux_sym_2804 v D.aux_sym_10417.B (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 7) a' ≤ 1 → aux_sym_2804 v D.aux_sym_10417.C (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 17) c ≤ 1 →
        ∀ t, v (x t) ≤ D.aux_sym_10417.aux_sym_631 v (ι t)) := by
  obtain ⟨σ, p1, p2⟩ := aux_lem_7490 v D.aux_sym_10417.B aux_sym_8154 (h.aux_sym_1698 v aux_sym_6979 (w := 7) (by omega) (by omega))
    ((aux_sym_6979 k K D.X s D.b h.branch N 7 M D.Q _ D.p (by omega) (h.aux_sym_3124.mono (by omega)) h.aux_sym_7090 (AuxNs146.aux_sym_208 h.p)).1 h.p.1)
  obtain ⟨σ', aux_sym_1323, aux_sym_1492⟩ := aux_lem_7490 v D.aux_sym_10417.C aux_sym_8154 (h.aux_sym_1698 v aux_sym_6979 (w := 17) (by omega) (by omega))
    ((aux_sym_6979 k K D.X s D.b h.branch N 17 M D.Q _ D.q (by omega) (h.aux_sym_3124.mono (by omega)) h.aux_sym_7090 (AuxNs146.aux_sym_208 h.q)).1 h.q.1)
  refine ⟨fun t => ((σ, t.1), (σ, t.2.1), (σ', t.2.2)), fun t => mul_pos (mul_pos (p1 _) (p1 _)) (aux_sym_1323 _),
    fun a a' c => ?_⟩
  obtain ⟨x, x1, aux_sym_9368⟩ := p2 a
  obtain ⟨y, aux_sym_2778, y2⟩ := p2 a'
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_1492 c
  refine ⟨fun t => x t.1 * y t.2.1 * z t.2.2, ?_, fun h1 h2 h3 t => ?_⟩
  · rw [x1, aux_sym_2778, aux_sym_7014, sum_lem_107]
    rfl
  · rw [map_mul, map_mul]
    exact mul_le_mul (mul_le_mul (aux_sym_9368 h1 _) (y2 h2 _) (v.nonneg _) (p1 _).le) (aux_sym_619 h3 _) (v.nonneg _)
      (mul_pos (p1 _) (p1 _)).le

theorem aux_le_lem_2252 (aux_sym_6589 : IsNonarchimedean v) (φ : Fin (dim g 32) → K) (hφ : ∀ i, φ i ∈ aux_sym_113 v {ψ | ∃ a a' c,
    aux_sym_2804 v D.aux_sym_10417.B (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 7) a ≤ 1 ∧ aux_sym_2804 v D.aux_sym_10417.B (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 7) a' ≤ 1 ∧
      aux_sym_2804 v D.aux_sym_10417.C (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 17) c ≤ 1 ∧ ψ = D.aux_decl_357 a a' c}) :
    detISupProdDef v (aux_sym_5600 D.Q φ) (wt v D.aux_sym_10417.b D.aux_sym_10417.ξ 32) ≤ D.aux_sym_10417.aux_sym_7269 v := by
  obtain ⟨ι, h1, h2⟩ := h.AuxNs334 v aux_sym_6979 aux_sym_8154
  have key (i) : ∃ c : _ → k, (∀ a, v (c a) ≤ 1 * D.aux_sym_10417.aux_sym_631 v (ι a)) ∧ φ i = ∑ a, c a • D.gen (ι a) := by
    obtain ⟨n, c, q, h3, h4⟩ := hφ i
    choose a a' c' n1 aux_sym_6544 aux_sym_1186 e using fun l => (h3 l).1
    choose x x1 aux_sym_9368 using fun l => h2 (a l) (a' l) (c' l)
    refine ⟨fun t => ∑ l, c l * x l t, fun t => MatrixDetNs48.aux_lem_504 aux_sym_6589 _ _ (by simpa using (h1 t).le) fun l _ => ?_, ?_⟩
    · rw [map_mul]
      exact mul_le_mul (h3 l).2 (aux_sym_9368 l (n1 l) (aux_sym_6544 l) (aux_sym_1186 l) t) (v.nonneg _) zero_le_one
    · simp only [h4, e, x1, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
  choose c c1 c2 using key
  simpa [← c2] using h.aux_le_lem_2273 v cl re aux_sym_6979 aux_sym_6589 ι c zero_le_one c1

theorem aux_lt_lem_92 (sp : AuxNs96.AuxNs263) (aux_sym_8840 : AuxNs1902) (aux_sym_6589 : IsNonarchimedean v) : 0 < D.aux_sym_10417.aux_sym_7269 v := by
  obtain ⟨ι, h1, h2⟩ := h.AuxNs334 v aux_sym_6979 aux_sym_8154
  obtain ⟨e, he⟩ := (aux_lem_44 sp D.X h.aux_sym_2928 h.two).2 32 (by omega)
  have key (i) : ∃ c : _ → k, ∑ a, c a • D.gen (ι a) = e i := by
    refine (Submodule.mem_span_range_iff_exists_fun k).mp (Submodule.span_le.mpr ?_
      (aux_sym_8840 k K D.X (h.aux_sym_2928 ▸ h.two) (AuxNs146.aux_sym_208 he i)))
    rintro _ ⟨a, ha, a', ha', c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := sum_eq_lem_763 h.p ha
    obtain ⟨a', rfl⟩ := sum_eq_lem_763 h.p ha'
    obtain ⟨c, rfl⟩ := sum_eq_lem_763 h.q hc
    obtain ⟨x, hx, -⟩ := h2 a a' c
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨x, hx.symm⟩
  choose c hc using key
  obtain ⟨t, ht⟩ := (Set.finite_range fun x : _ × _ => v (c x.1 x.2) / D.aux_sym_10417.aux_sym_631 v (ι x.2)).bddAbove
  have h3 := h.aux_le_lem_2273 v cl re aux_sym_6979 aux_sym_6589 ι c (le_max_left 0 t) fun i a =>
    (div_le_iff₀ (h1 a)).mp ((ht ⟨(i, a), rfl⟩).trans (le_max_right _ _))
  simp only [hc] at h3
  have h4 := ((aux_sym_8154 k _ _ (aux_sym_5600 D.Q e)).2 v _ fun j => (h.aux_sym_1698 v aux_sym_6979 (by omega) le_rfl j).le).2.2.2.2
    ((aux_sym_6979 k K D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.aux_sym_3124 h.aux_sym_7090 (AuxNs146.aux_sym_208 he)).1 he.1)
    (h.aux_sym_1698 v aux_sym_6979 (by omega) le_rfl)
  exact pos_of_mul_pos_right (h4.trans_le h3) (by positivity)

end AuxNs6173.aux_sym_7050

end aux_sym_5167.AuxNs6225.AuxNs1402.AuxNs77
