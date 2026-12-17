import Proofs.Measure.MeasurableMeasureIntegralDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.MvpolyPolyNs15
open aux_sym_10601.A MvPolynomial Filter Topology Classical

def aux_sym_176 {κ R : Type} [CommMonoid R] (n : ℕ) (t : κ → R) : (Fin n → κ) → R := fun u => ∏ i, t (u i)

theorem aux_eq_lem_204 {κ R : Type} [CommMonoid R] (n : ℕ) (t : κ → R) :
    Set.range (fun k : κ × (Fin n → κ) => t k.1 * aux_sym_176 n t k.2) = Set.range (aux_sym_176 (n + 1) t) := by
  ext a; constructor
  · rintro ⟨⟨k, u⟩, rfl⟩; exact ⟨Fin.cons k u, by simp [aux_sym_176, Fin.prod_univ_succ]⟩
  · rintro ⟨u, rfl⟩; exact ⟨(u 0, Fin.tail u), by simp [aux_sym_176, Fin.prod_univ_succ, Fin.tail]⟩

theorem submodule_complex_eq_lem {κ R : Type} [CommRing R] [Algebra ℂ R] (t : κ → R) (n : ℕ) :
    Submodule.span ℂ (Set.range t) ^ n = .span ℂ (Set.range (aux_sym_176 n t)) := by
  induction n with
  | zero => rw [pow_zero, Submodule.one_eq_span]; congr 1; ext; simp [aux_sym_176, eq_comm]
  | succ n ih => rw [pow_succ', ih, Submodule.span_mul_span, ← aux_eq_lem_204]; congr 1; ext a; simp [Set.mem_mul]

variable {κ : Type} [Fintype κ]

theorem aux_sym_378 {n : ℕ} {P : aux_sym_360 κ} (h : P.IsHomogeneous n) : ∃ a : (Fin n → κ) → ℂ, ∀ x, eval x P = ∑ u, a u * aux_sym_176 n x u := by
  have : P ∈ Submodule.span ℂ (Set.range (aux_sym_176 n (X : κ → aux_sym_360 κ))) := by
    rw [← submodule_complex_eq_lem, ← homogeneousSubmodule_one_eq_span_X, homogeneousSubmodule_one_pow]; exact h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
  exact ⟨a, fun x => by simp [aux_sym_176, smul_eval]⟩

omit [Fintype κ] in
theorem aux_eq_lem_2920 (n : ℕ) (c : ℂ) (x : κ → ℂ) (u : Fin n → κ) : aux_sym_176 n (c • x) u = c ^ n * aux_sym_176 n x u := by
  simp [aux_sym_176, Finset.prod_mul_distrib]

theorem aux_lem_5346 {n : ℕ} {P : aux_sym_360 κ} (h : P.IsHomogeneous n) (c : ℂ) (x : κ → ℂ) : eval (c • x) P = c ^ n * eval x P := by
  obtain ⟨a, ha⟩ := aux_sym_378 h
  rw [ha, ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [aux_eq_lem_2920]; ring

theorem aux_sym_215 (g : aux_sym_360 κ) (x : κ → ℂ) : ∃ q : Polynomial ℂ, (∀ c, q.eval c = eval (c • x) g) ∧
    ∀ n, q.coeff n = eval x (homogeneousComponent n g) := by
  refine ⟨∑ e ∈ Finset.range (g.totalDegree + 1), Polynomial.monomial e (eval x (homogeneousComponent e g)), fun c => ?_, fun n => ?_⟩
  · conv_rhs => rw [← sum_homogeneousComponent g]
    rw [Polynomial.eval_finsetSum, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [aux_lem_5346 (homogeneousComponent_isHomogeneous e g), Polynomial.eval_monomial, mul_comm]
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [homogeneousComponent_eq_zero n g (by omega), map_zero]

omit [Fintype κ] in
theorem eval_iff_of_ideal_complex_lem {p : Ideal (aux_sym_360 κ)} {x : κ → ℂ} : x ∈ aux_sym_1908 p ↔ ∀ g ∈ p, eval x g = 0 := by
  simp only [aux_sym_1908, aux_sym_10583.aux_sym_407, Set.mem_ofPred_eq, SetLike.le_def, RingHom.mem_ker, aeval_eq_eval]

theorem aux_sym_1793 {d : ℕ} (C : aux_sym_10149 d) : ∃ (n : ℕ) (b : Matrix (Fin (n + d) → C.κ) ((Fin n → C.κ) × C.κ) ℂ), ∀ x ∈ aux_sym_1908 C.J,
    aux_sym_176 (n + d) x = b.mulVec fun k => aux_sym_176 n x k.1 * ev C.F x k.2 := by
  have h1 : Ideal.span (Set.range (X : C.κ → aux_sym_360 C.κ)) ≤ (C.J ⊔ Ideal.span (Set.range C.F)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
    rintro _ ⟨k, rfl⟩ x hx
    have : x = 0 := C.nz x (eval_iff_of_ideal_complex_lem.2 fun g hg => hx g (Ideal.mem_sup_left hg))
      (funext fun j => hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))
    simp [this]
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (Submodule.fg_span (Set.finite_range _))
  have h2 : ∀ w : Fin (n + d) → C.κ, ∃ b : (Fin n → C.κ) × C.κ → ℂ, ∀ x ∈ aux_sym_1908 C.J,
      aux_sym_176 (n + d) x w = ∑ k, b k * (aux_sym_176 n x k.1 * ev C.F x k.2) := fun w => by
    have h3 : aux_sym_176 (n + d) X w ∈ Ideal.span (Set.range (X : C.κ → aux_sym_360 C.κ)) ^ (n + d) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ => Ideal.span (Set.range (X : C.κ → aux_sym_360 C.κ)))
        (x := fun i => X (w i)) fun i _ => Ideal.subset_span ⟨w i, rfl⟩
      simpa [aux_sym_176] using this
    obtain ⟨j, hj, f, hf, e⟩ := Submodule.mem_sup.1 (hn (Ideal.pow_le_pow_right (Nat.le_add_right n d) h3))
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
    choose a ha using fun k => aux_sym_378 (homogeneousComponent_isHomogeneous n (g k))
    refine ⟨fun k => a k.2 k.1, fun x hx => ?_⟩
    choose q hq hq' using fun k => aux_sym_215 (g k) x
    have h4 : Polynomial.C (aux_sym_176 (n + d) x w) * Polynomial.X ^ (n + d) =
        ∑ k, Polynomial.C (ev C.F x k) * q k * Polynomial.X ^ d := Polynomial.funext fun c => by
      have := congrArg (eval (c • x)) e
      rw [map_add, eval_iff_of_ideal_complex_lem.1 (C.cone x hx c) j hj, zero_add, map_sum] at this
      have h5 : eval (c • x) (aux_sym_176 (n + d) X w) = aux_sym_176 (n + d) (c • x) w := by simp [aux_sym_176]
      rw [h5, aux_eq_lem_2920] at this
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, hq]
      rw [mul_comm, ← this]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, aux_lem_5346 (C.hom k), ev]; ring
    have h5 := congrArg (Polynomial.coeff · (n + d)) h4
    simp only [Polynomial.coeff_X_pow_self, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_C_mul, hq', ha] at h5
    rw [h5, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  choose b hb using h2
  exact ⟨n, b, fun x hx => funext fun w => hb w x hx⟩

omit [Fintype κ] in
theorem aux_lem_6059 (n : ℕ) {x : κ → ℂ} (hx : x ≠ 0) : aux_sym_176 n x ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  exact Function.ne_iff.2 ⟨fun _ => k, by simpa [aux_sym_176] using fun h => (hk h).elim⟩

theorem aux_eq_lem_32 (H : integrableIntegralMatrixDef) (A : AuxStruct122) {κ' : Type} [Fintype κ'] {x : κ → ℂ} {y : κ' → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Set.range y = Set.range x) : A.h y = A.h x :=
  le_antisymm ((H A κ κ' x hx).2.2.2.2.2.1 y hy (h ▸ Set.subset_insert _ _))
    ((H A κ' κ y hy).2.2.2.2.2.1 x hx (h ▸ Set.subset_insert _ _))

omit [Fintype κ] in
theorem aux_lem_24026 {κ' : Type} {x : κ → ℂ} {y : κ' → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : (fun k : κ × κ' => x k.1 * y k.2) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(k, j), mul_ne_zero hk hj⟩

theorem eq_of_complex_lem_357 (H : integrableIntegralMatrixDef) (A : AuxStruct122) {x : κ → ℂ} (hx : x ≠ 0) (n : ℕ) : A.h (aux_sym_176 n x) = n * A.h x := by
  induction n with
  | zero =>
    obtain ⟨k, -⟩ := Function.ne_iff.1 hx
    rw [← (H A κ κ x hx).2.2.2.1 0]
    refine aux_eq_lem_32 H A (Function.ne_iff.2 ⟨k, by simp⟩) (aux_lem_6059 0 hx) ?_
    have : Nonempty κ := ⟨k⟩
    ext; simp [aux_sym_176, eq_comm]
  | succ n ih =>
    rw [← aux_eq_lem_32 H A (aux_lem_6059 _ hx) (aux_lem_24026 hx (aux_lem_6059 n hx)) (aux_eq_lem_204 n x), (H A κ _ x hx).2.2.2.2.1 _ (aux_lem_6059 n hx), ih]
    push_cast; ring

theorem aux_sym_302 (H : integrableIntegralMatrixDef) (A : AuxStruct122) {d : ℕ} (C : aux_sym_10149 d) : ∃ c, ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 → |A.h (ev C.F x) - d * A.h x| ≤ c := by
  obtain ⟨n, b, hb⟩ := aux_sym_1793 C
  choose a ha using fun k => aux_sym_378 (C.hom k)
  refine ⟨max (A.h (fun k : _ × _ => b k.1 k.2) + Real.log (Fintype.card ((Fin n → C.κ) × C.κ)))
    (A.h (fun k : _ × _ => Matrix.of a k.1 k.2) + Real.log (Fintype.card (Fin d → C.κ))), fun x hx h0 => ?_⟩
  have hF : ev C.F x ≠ 0 := fun h => h0 (C.nz x hx h)
  have e : ev C.F x = (Matrix.of a).mulVec (aux_sym_176 d x) := funext fun k => ha k x
  have h1 := (H A _ _ _ (aux_lem_6059 d h0)).2.2.2.2.2.2.1 (Matrix.of a) (e ▸ hF)
  have h2 := (H A _ _ _ (aux_lem_24026 (aux_lem_6059 n h0) hF)).2.2.2.2.2.2.1 b (hb x hx ▸ aux_lem_6059 _ h0)
  rw [← e, eq_of_complex_lem_357 H A h0] at h1
  rw [← hb x hx, eq_of_complex_lem_357 H A h0, (H A _ _ _ (aux_lem_6059 n h0)).2.2.2.2.1 _ hF, eq_of_complex_lem_357 H A h0] at h2
  rw [Nat.cast_add] at h2
  exact abs_le.2 ⟨by rw [neg_le]; exact le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩

theorem aux_sym_5337 {d c : ℝ} (hd : 2 ≤ d) {a : ℕ → ℝ} (h : ∀ l, |a (l + 1) - d * a l| ≤ c) : ∃ L,
    Tendsto (fun l => a l / d ^ l) atTop (𝓝 L) ∧ ∀ l, |a l - d ^ l * L| ≤ c / d / (1 - d⁻¹) := by
  have h0 : 0 < d := by linarith
  have hr : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hu : ∀ l, dist (a l / d ^ l) (a (l + 1) / d ^ (l + 1)) ≤ c / d * d⁻¹ ^ l := fun l => by
    have : a (l + 1) / d ^ (l + 1) - a l / d ^ l = (a (l + 1) - d * a l) / d ^ (l + 1) := by field_simp; ring
    rw [dist_comm, Real.dist_eq, this, abs_div, abs_of_pos (pow_pos h0 _)]
    refine (div_le_div_of_nonneg_right (h l) (pow_pos h0 _).le).trans_eq ?_
    rw [inv_pow]; field_simp; ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hu)
  refine ⟨L, hL, fun l => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto _ _ hr hu hL l
  have : a l - d ^ l * L = d ^ l * (a l / d ^ l - L) := by field_simp
  rw [this, abs_mul, abs_of_pos (pow_pos h0 _), ← Real.dist_eq]
  refine (mul_le_mul_of_nonneg_left h1 (pow_pos h0 _).le).trans_eq ?_
  rw [inv_pow, ← mul_div_assoc]; congr 1; field_simp

theorem aux_sym_260 (K : aux_sym_3208) (H : integrableIntegralMatrixDef) (G : auxDef_11946) : aux_decl_241 := by
  intro d C hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_6565 : ∀ x ∈ aux_sym_1908 C.J, x ≠ 0 → ∀ l, (ev C.F)^[l] x ∈ aux_sym_1908 C.J ∧ (ev C.F)^[l] x ≠ 0 := fun x hx h0 l => by
    induction l with
    | zero => exact ⟨hx, h0⟩
    | succ l ih => rw [Function.iterate_succ_apply']; exact ⟨C.maps ih.1, fun h => ih.2 (C.nz _ ih.1 h)⟩
  refine ⟨fun A => ?_, ?_, fun ι p s hp hs hι => ?_⟩
  · obtain ⟨c, hc⟩ := aux_sym_302 H A.toAuxStruct122 C
    refine ⟨c / d / (1 - (d : ℝ)⁻¹), fun x hx h0 => ?_⟩
    have hi := aux_sym_6565 x hx h0
    obtain ⟨L, hL, hb⟩ := aux_sym_5337 hd' (a := fun l => A.h ((ev C.F)^[l] x)) fun l => by
      simp only [Function.iterate_succ_apply']; exact hc _ (hi l).1 (hi l).2
    rw [show aux_sym_10601.A.aux_sym_260 A C x = L from hL.limUnder_eq]
    refine ⟨hb, fun h => ?_, fun ⟨a, b, hab, e, he⟩ => ?_⟩
    · choose a ha using fun k => aux_sym_378 (C.hom k)
      let S : Finset ℂ := Finset.univ.image x ∪ Finset.univ.image fun k : C.κ × _ => a k.1 k.2
      have hS : ∀ l k, (ev C.F)^[l] x k ∈ Subfield.closure (S : Set ℂ) := fun l => by
        induction l with
        | zero => exact fun k => Subfield.subset_closure (by simp [S])
        | succ l ih =>
          intro k
          rw [Function.iterate_succ_apply', ev, ha]
          exact sum_mem fun u _ => mul_mem (Subfield.subset_closure (Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(k, u), Finset.mem_univ _, rfl⟩)))) (prod_mem fun i _ => ih _)
      choose k hk using fun l => Function.ne_iff.1 (hi l).2
      have hm : ∀ l m, (((ev C.F)^[l] x (k l))⁻¹ • (ev C.F)^[l] x) m ∈
          {a ∈ Subfield.closure (S : Set ℂ) | A.h ![1, a] ≤ c / d / (1 - (d : ℝ)⁻¹)} := fun l m => by
          refine ⟨mul_mem (inv_mem (hS l _)) (hS l m), ?_⟩
          have h1 := hb l
          rw [h, mul_zero, sub_zero, ← (H A.toAuxStruct122 _ C.κ _ (hi l).2).2.2.1 _ (inv_ne_zero (hk l))] at h1
          refine ((H A.toAuxStruct122 _ _ _ (smul_ne_zero (inv_ne_zero (hk l)) (hi l).2)).2.2.2.2.2.1 _
            (Function.ne_iff.2 ⟨0, by simp⟩) ?_).trans (le_of_abs_le h1)
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · exact Or.inr ⟨k l, inv_mul_cancel₀ (hk l)⟩
          · exact Or.inr ⟨m, rfl⟩
      obtain ⟨i, j, hij, e⟩ := (Set.Finite.pi' fun _ : C.κ => A.aux_sym_9307 S (c / d / (1 - (d : ℝ)⁻¹))).exists_lt_map_eq_of_forall_mem
        (f := fun l => ((ev C.F)^[l] x (k l))⁻¹ • (ev C.F)^[l] x) (by exact hm)
      refine ⟨i, j, hij, (ev C.F)^[j] x (k j) * ((ev C.F)^[i] x (k i))⁻¹, ?_⟩
      rw [mul_smul, e, smul_inv_smul₀ (hk j)]
    · have h1 : ∀ l, A.h ((ev C.F)^[l + b] x) = A.h ((ev C.F)^[l + a] x) := fun l => by
        have : ∃ e : ℂ, (ev C.F)^[l + b] x = e • (ev C.F)^[l + a] x := by
          induction l with
          | zero => exact ⟨e, by simpa using he⟩
          | succ l ih =>
            obtain ⟨e, he⟩ := ih
            refine ⟨e ^ d, ?_⟩
            rw [add_right_comm, add_right_comm l 1 a, Function.iterate_succ_apply', Function.iterate_succ_apply', he]
            generalize (ev C.F)^[l + a] x = y
            exact funext fun k => aux_lem_5346 (C.hom k) e y
        obtain ⟨e, he⟩ := this
        rw [he]
        exact (H A.toAuxStruct122 _ C.κ _ (hi _).2).2.2.1 e fun h => (hi (l + b)).2 (by rw [he, h, zero_smul])
      have h2 : ∀ m : ℕ, Tendsto (fun l => A.h ((ev C.F)^[l + m] x) / d ^ l) atTop (𝓝 (d ^ m * L)) := fun m => by
        refine (((tendsto_add_atTop_iff_nat m).2 hL).const_mul ((d : ℝ) ^ m)).congr fun l => ?_
        rw [pow_add]; field_simp
      have h3 := h2 b
      simp only [h1] at h3
      exact (mul_eq_mul_right_iff.1 (tendsto_nhds_unique (h2 a) h3)).resolve_left (pow_lt_pow_right₀ (by linarith) hab).ne
  · obtain ⟨-, c, hc⟩ := G _ d C.F (aux_sym_1908 C.J) hd C.hom (K _ C.J).2.2.2.1.1 fun x hx => ⟨C.maps hx, C.nz x hx, C.cone x hx⟩
    exact ⟨c, fun x hx h0 l => ((hc l).2 x hx h0).1⟩
  · have := Fintype.ofFinite ι
    obtain ⟨n, b, hb⟩ := aux_sym_1793 C
    by_cases h0 : aux_sym_251 p s = 0
    · refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_⟩
      · rw [Submodule.one_eq_span]; exact Submodule.fg_span_singleton _
      · rw [h0, zero_pow (by omega), mul_zero, zero_mul]; exact bot_le
    refine ⟨1, aux_sym_251 p s ^ n, one_ne_zero, pow_ne_zero n h0, (Submodule.fg_span (Set.finite_range _)).pow n, ?_⟩
    rw [← Submodule.one_eq_span, one_mul, ← pow_add, add_comm, aux_sym_251, submodule_complex_eq_lem, submodule_complex_eq_lem, mul_comm, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have e : Ideal.Quotient.mk p (aux_sym_176 (n + d) s w) = Ideal.Quotient.mk p (∑ k, b w k • (aux_sym_176 n s k.1 * bind₁ s (C.F k.2))) := by
      refine Ideal.Quotient.eq.2 (((K ι p).1 hp).2.1 _ fun x hx => ?_)
      have h1 := congrFun (hb _ (hs hx)) w
      have h2 : ∀ f, eval x (bind₁ s f) = eval (ev s x) f := fun f => eval₂Hom_bind₁ _ _ _ _
      simpa [aux_sym_176, Matrix.mulVec, dotProduct, ev, smul_eval, sub_eq_zero, h2] using h1
    have e2 : ∀ m u, aux_sym_176 m (fun k => Ideal.Quotient.mk p (s k)) u = Ideal.Quotient.mk p (aux_sym_176 m s u) := fun m u => by simp [aux_sym_176]
    rw [SetLike.mem_coe, e2, e, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sum]
    refine sum_mem fun k _ => ?_
    rw [map_smul, map_mul]
    exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.subset_span ⟨k.1, e2 _ _⟩) (Submodule.subset_span ⟨k.2, rfl⟩))

end aux_sym_10601.MvpolyPolyNs15
