module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs1026
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem aux_lem_25806 {N N' : ℕ} {x : F} {B B' : ℝ} (h : auxDef_4924 w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : auxDef_4924 w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem aux_lem_6846 {x : F} {B : ℝ} (h : w x ≤ B) : auxDef_4924 w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem aux_lem_32111 {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    auxDef_4924 w N x B :=
  aux_lem_25806 w (aux_lem_6846 w h) hN hB zero_le_one

theorem aux_lem_30923 {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : auxDef_4924 w N x B)
    (hy : auxDef_4924 w N' y B') : auxDef_4924 w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem card_sum_mem_of_finset_lem_9 {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, auxDef_4924 w N (x i) B) : auxDef_4924 w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem aux_lem_24920 {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : auxDef_4924 w N (ρ * x) B')
    (hB : B' = w ρ * B) : auxDef_4924 w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem eval_of_poly_coeff_lem_4 (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : auxDef_4924 w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := card_sum_mem_of_finset_lem_9 w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    aux_lem_6846 w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem aux_lem_29060 {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : auxDef_4924 w N x (B * w d))
    (hu : auxDef_4924 w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    auxDef_4924 w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem aux_eq_lem_9768 {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem card_eval_of_poly_lem {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, auxDef_4924 w G₃ (e l) (ν ^ G₃)) (aux_sym_6589 : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    auxDef_4924 w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have h_step_12390 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := card_sum_mem_of_finset_lem_9 w univ _ hB fun l _ => card_sum_mem_of_finset_lem_9 w univ _ hB fun i _ =>
    aux_lem_30923 w (aux_lem_30923 w (eval_of_poly_coeff_lem_4 w (c l i) (hc l i).1 (hc l i).2 hz h_step_12390) (he l))
      (aux_lem_6846 w (aux_sym_6589 i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def ringHomAlgHomDef_42 (O : aux_decl_252 F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = aux_sym_42 O f) ∧
  (∀ c : F, aux_sym_42 O (algebraMap F K c) = c) ∧ ∀ f, aux_sym_42 O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : aux_decl_252 F K}

theorem aux_lem_4782 (hO : ringHomAlgHomDef_42 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    aux_sym_42 O (f + g) = aux_sym_42 O f + aux_sym_42 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem aux_lem_10141 (hO : ringHomAlgHomDef_42 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    aux_sym_42 O (f * g) = aux_sym_42 O f * aux_sym_42 O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem aux_sym_1622 (hO : ringHomAlgHomDef_42 O) (c : F) : aux_sym_42 O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem aux_lem_17322 (hO : ringHomAlgHomDef_42 O) : aux_sym_42 O 0 = 0 := by
  simpa using aux_sym_1622 hO 0

theorem aux_lem_32152 (hO : ringHomAlgHomDef_42 O) : aux_sym_42 O 1 = 1 := by
  simpa using aux_sym_1622 hO 1

theorem aux_lem_26912 (hO : ringHomAlgHomDef_42 O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    aux_sym_42 O (f ^ n) = aux_sym_42 O f ^ n := by
  induction n with
  | zero => simpa using aux_lem_32152 hO
  | succ n ih => rw [pow_succ, aux_lem_10141 hO (pow_mem hf n) hf, ih, pow_succ]

theorem sum_lem_261 (hO : ringHomAlgHomDef_42 O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ aux_sym_42 O (∑ i ∈ s, f i) = ∑ i ∈ s, aux_sym_42 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_17322 hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have aux_sym_8343 := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem aux_sym_8343 ih'.1, by rw [aux_lem_4782 hO aux_sym_8343 ih'.1, ih'.2]⟩

theorem aux_eq_lem_3603 (hO : ringHomAlgHomDef_42 O) {f : K} (hf : f ∈ O.1) (h : aux_sym_42 O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ aux_sym_42 O f⁻¹ = (aux_sym_42 O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact h (aux_lem_17322 hO)
  refine ⟨hi, ?_⟩
  have := aux_lem_10141 hO hf hi
  rw [mul_inv_cancel₀ aux_sym_706, aux_lem_32152 hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem aux_eq_lem_15499 (hO : ringHomAlgHomDef_42 O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : aux_sym_42 O g ≠ 0) : aux_sym_42 O (f / g) = aux_sym_42 O f / aux_sym_42 O g := by
  obtain ⟨hi, aux_sym_6589⟩ := aux_eq_lem_3603 hO hg h
  rw [div_eq_mul_inv, aux_lem_10141 hO hf hi, aux_sym_6589, div_eq_mul_inv]

theorem aeval_eq_lem_55 (hO : ringHomAlgHomDef_42 O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ aux_sym_42 O (aeval x p) = p.eval (aux_sym_42 O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (aux_sym_1622 hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [aux_lem_4782 hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (aux_sym_42 O x) =
        (C a * X ^ n).eval (aux_sym_42 O x) * aux_sym_42 O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [aux_lem_10141 hO h.1 hx, h.2]⟩

theorem aeval_eval_of_poly_lem_2 (hO : ringHomAlgHomDef_42 O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (aux_sym_6589 : ∀ i, v i ∈ O.1) :
    aux_sym_42 O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (aux_sym_42 O x) * aux_sym_42 O (e l) * aux_sym_42 O (v i) := by
  have h_step_12338 : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      aux_sym_42 O (aeval x (c l i) * e l * v i) =
        (c l i).eval (aux_sym_42 O x) * aux_sym_42 O (e l) * aux_sym_42 O (v i) := by
    intro l i
    have h1 := aeval_eq_lem_55 hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (aux_sym_6589 i), ?_⟩
    rw [aux_lem_10141 hO (mul_mem h1.1 (he l)) (aux_sym_6589 i), aux_lem_10141 hO h1.1 (he l), h1.2]
  have aux_sym_10077 : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      aux_sym_42 O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (aux_sym_42 O x) * aux_sym_42 O (e l) * aux_sym_42 O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := sum_lem_261 hO univ _ fun i _ => (h_step_12338 l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (h_step_12338 l i).2⟩
  obtain ⟨-, h2⟩ := sum_lem_261 hO univ _ fun l _ => (aux_sym_10077 l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (aux_sym_10077 l).2
end Values

section auxDef_1642
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_10111 {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_30459, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_30459 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem aux_lem_31758 {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : aux_sym_96 F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply aux_le_lem_10111 _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply aux_le_lem_10111 _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem aux_lem_13100 {t y : K} {g : ℕ} {H : ℝ} (aux_sym_9449 : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : aux_sym_96 F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [aux_sym_9449]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply aux_le_lem_10111 _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply aux_le_lem_10111 _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end auxDef_1642

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_lem_27505 (𝓑 : AuxNs143 F K) {O : aux_decl_252 F K} (hO : ringHomAlgHomDef_42 O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (aux_sym_42 O x) ≤ 1) (hr : r ∈ O.1) (hr0 : aux_sym_42 O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ auxDef_4924 w G₃ (aux_sym_42 O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ auxDef_4924 w G₃ (aux_sym_42 O (gen i)) (ν ^ G₃))
    (aux_sym_6589 : ∀ i, v i ∈ O.1 ∧ w (aux_sym_42 O (v i)) = w (aux_sym_42 O r) * w (aux_sym_42 O (𝓑.D (gen i))))
    (hpos : ∃ i, aux_sym_42 O (𝓑.D (gen i)) ≠ 0) (aux_sym_8036 : ∀ i, 𝓑.D (gen i) ≠ 0 → aux_sym_42 O (gen i) ≠ 0)
    (h_step_16278 : ∀ a, 𝓑.s a ∈ O.1) (h_step_11963 : ∀ a b, 𝓑.aux_decl_280 a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.aux_decl_280 a b = ∑ l, ∑ i, aeval x (c l i) * e l * auxDef_12205 v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, auxDef_4924 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (aux_sym_42 O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (aux_sym_42 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (aux_sym_42 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (aux_sym_42 O (𝓑.s a)) ≤ w (aux_sym_42 O (𝓑.D u)) ∧
          w (aux_sym_42 O (𝓑.aux_decl_280 a b)) ≤ w (aux_sym_42 O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (aux_sym_42 O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (aux_sym_42 O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, aux_lem_17322 hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := aux_sym_8036 i₀ hD0
  have hrw : 0 < w (aux_sym_42 O r) := w.pos hr0
  have h_step_12914 : ∀ i, w (aux_sym_42 O (v i)) ≤ w (aux_sym_42 O r) * w (aux_sym_42 O (𝓑.D (gen i₀))) := fun i => by
    rw [(aux_sym_6589 i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have h_step_12390 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have aux_sym_4336 : ∀ a, auxDef_4924 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (aux_sym_42 O (𝓑.s a))
      (ν * ν ^ G₃ * w (aux_sym_42 O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := card_eval_of_poly_lem w c (fun l => aux_sym_42 O (e l)) (fun i => aux_sym_42 O (v i)) hxw hν hc
      (fun l => (he l).2) h_step_12914 (by positivity)
    rw [← aeval_eval_of_poly_lem_2 hO hx c e v (fun l => (he l).1) (fun i => (aux_sym_6589 i).1), ← heq,
      aux_lem_10141 hO hr (h_step_16278 a), Fintype.card_option, Fintype.card_fin] at h2
    exact aux_lem_24920 w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := aux_lem_29060 w (aux_sym_4336 a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← aux_eq_lem_15499 hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have h_step_41195 : w (aux_sym_42 O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have h_step_13940 : ∀ a, w (aux_sym_42 O (𝓑.s a)) ≤ w (aux_sym_42 O (𝓑.D (gen i₀))) := fun a => by
      simpa using (aux_sym_4336 a).2 hw
    have hwr : ∀ a b, w (aux_sym_42 O (𝓑.aux_decl_280 a b)) ≤ w (aux_sym_42 O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (aux_sym_42 O r) * w (aux_sym_42 O (𝓑.D (gen i₀))) := by positivity
      have aux_sym_6778 : ∀ i, auxDef_12205 v i ∈ O.1 ∧
          w (aux_sym_42 O (auxDef_12205 v i)) ≤ (w (aux_sym_42 O r) * w (aux_sym_42 O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have aux_sym_3145 := mul_mem (aux_sym_6589 i.1).1 (aux_sym_6589 i.2.1).1
        refine ⟨mul_mem aux_sym_3145 (aux_sym_6589 i.2.2).1, ?_⟩
        simp only [auxDef_12205]
        rw [aux_lem_10141 hO aux_sym_3145 (aux_sym_6589 i.2.2).1, aux_lem_10141 hO (aux_sym_6589 i.1).1 (aux_sym_6589 i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (h_step_12914 _) (h_step_12914 _) (w.nonneg _) hX) (h_step_12914 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := card_eval_of_poly_lem w c (fun l => aux_sym_42 O (e l))
        (fun i => aux_sym_42 O (auxDef_12205 v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (aux_sym_6778 i).2) (by positivity)
      rw [← aeval_eval_of_poly_lem_2 hO hx c e _ (fun l => (he l).1) (fun i => (aux_sym_6778 i).1), ← heq,
        aux_lem_10141 hO (pow_mem hr 3) (h_step_11963 a b), aux_lem_26912 hO hr] at h2
      exact (aux_lem_24920 w (pow_ne_zero 3 hr0) h2 (B := w (aux_sym_42 O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le h_step_41195 with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨h_step_13940 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [aux_lem_4782 hO (hgen i₀).1 (one_mem _), aux_lem_32152 hO]
        exact aux_eq_lem_9768 w hw h
      · rw [hD1]
        exact ⟨h_step_13940 a, hwr a b⟩
end Point

end AuxNs3019.AuxNs6255.AuxNs1026
