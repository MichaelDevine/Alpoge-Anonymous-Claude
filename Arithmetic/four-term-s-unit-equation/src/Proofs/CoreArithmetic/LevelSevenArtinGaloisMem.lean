import Proofs.CoreArithmetic.LevelSevenCoreArithmeticIff

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem artin_galois_mem_lem_70 {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ IsPolynomialRingsLePred30 N L → g ∈ IsPolynomialRingsLePred30 M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem core_arithmetic_mem_lem_838 {N : ℕ} {L : List F} {g : F} : g ∈ IsPolynomialRingsLePred30 N L → g⁻¹ ∈ IsPolynomialRingsLePred30 N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem core_arithmetic_ne_zero_lem_624 {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ IsPolynomialRingsLePred30 N L → g ^ n ∈ IsPolynomialRingsLePred30 (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem core_arithmetic_mem_lem_270 {N M : ℕ} {L : List F} {g h : F} (matrixLinearDef_936 : g ≠ 0) :
    g ∈ IsPolynomialRingsLePred30 N L → h ∈ IsPolynomialRingsLePred30 M L → g * h ∈ IsPolynomialRingsLePred30 (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 matrixLinearDef_936 i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem core_arithmetic_mem_lem_1326 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : artinGaloisDef_26 D (u i / u j) ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def linearRecurrenceDef (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * artinGaloisDef_26 D (u i / u j) ^ 7))
theorem core_arithmetic_eq_lem_14130 {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = norm_le_lem w u) (i j : Fin 4) :
    pp D w u i j = w (linearRecurrenceDef D u i j n) := by
  unfold pp linearRecurrenceDef
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem core_arithmetic_mem_lem_864 (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    linearRecurrenceDef D u i j n ∈ IsPolynomialRingsLePred30 11 (complex_analytic_eq_lem_98 D δ u) :=
  have m := fun i => card_le_lem_556 one_pos (combinatorics_graph_mem_lem_4 D δ u i)
  core_arithmetic_mem_lem_270 (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (core_arithmetic_ne_zero_lem_624 2 (core_arithmetic_mem_lem_838 (m n)))
    (core_arithmetic_mem_lem_270 (hu i) (m i) (core_arithmetic_mem_lem_270 (hu j) (m j) (core_arithmetic_ne_zero_lem_624 7 (card_le_lem_556 one_pos (core_arithmetic_mem_lem_1326 δ u i j)))))
theorem core_arithmetic_le_lem_5818 (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ tensor_liouville_eq_lem D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem core_arithmetic_exists_lem_948 {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = norm_le_lem w u ∧
    tensor_liouville_eq_lem D w u = w (linearRecurrenceDef D u i j n) ∧ linearRecurrenceDef D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := core_arithmetic_exists_lem_818 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : tensor_liouville_eq_lem D w u = w (linearRecurrenceDef D u c.1 c.2 n) := hc.trans (core_arithmetic_eq_lem_14130 hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.core_arithmetic_exists_lem_1016
  have := core_arithmetic_le_lem_5818 (D := D) w u i j
  rw [e, z, core_arithmetic_eq_lem_14130 hn] at this
  simp [linearRecurrenceDef, artinGaloisDef_26, s.ne, h] at this
theorem core_arithmetic_eq_lem_346 {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = norm_le_lem w u)
    (h : ∀ k l, w (linearRecurrenceDef D u k l n) ≤ w (linearRecurrenceDef D u i j n)) : tensor_liouville_eq_lem D w u = w (linearRecurrenceDef D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (core_arithmetic_eq_lem_14130 hn c.1 c.2).trans_le (h _ _)) ((core_arithmetic_eq_lem_14130 hn i j).symm.trans_le (core_arithmetic_le_lem_5818 w u i j))

theorem core_arithmetic_le_lem_482 {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : IsPolynomialRingsIffPred48 (v (u n)) = IsPolynomialRingsIffPred48 (norm_le_lem v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → 0 ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ -1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (f : ∀ i, nat_deg_exists_lem v u i = 0 ∨ 7 ≤ nat_deg_exists_lem v u i) (n0 : linearRecurrenceDef D u i j n ≠ 0) : 0 ≤ IsPolynomialRingsIffPred48 (v (linearRecurrenceDef D u i j n)) := by
  have artin_galois_eq_lem_252 : artinGaloisDef_26 D (u i / u j) ≠ 0 := fun z => n0 (by simp [linearRecurrenceDef, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => artin_galois_eq_lem_252 (by simp [artinGaloisDef_26, z])
  have abelianHeightsDef_526 := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → IsPolynomialRingsIffPred48 (v (a * b)) = IsPolynomialRingsIffPred48 (v a) + IsPolynomialRingsIffPred48 (v b) := fun a b ha hb => by
    rw [map_mul, artin_galois_ne_zero_lem_252 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → IsPolynomialRingsIffPred48 (v (a ^ k)) = k * IsPolynomialRingsIffPred48 (v a) := fun a k ha => by
    rw [map_pow, abs_ne_zero_lem_230 (by simpa)]
  have a1 := M _ _ abelianHeightsDef_526 (hu j)
  have a2 := M _ _ artin_galois_eq_lem_252 abelianHeightsDef_526
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show artinGaloisDef_26 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ abelianHeightsDef_526] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, norm_eventually_lem_12] at a3
  have := h1 _ d0; have artin_galois_mem_lem_526 := f i; have fj := f j
  unfold nat_deg_exists_lem at artin_galois_mem_lem_526 fj
  rw [linearRecurrenceDef, M _ _ (by simp [hu]) (by simp [hu, artin_galois_eq_lem_252]), M _ _ (hu i) (by simp [hu, artin_galois_eq_lem_252]), M _ _ (hu j) (by simp [artin_galois_eq_lem_252]),
    P _ _ (inv_ne_zero (hu n)), P _ _ artin_galois_eq_lem_252]
  push_cast; omega

theorem core_arithmetic_subset_lem_64 : IsAbelianHeightsEqPred342 := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, tensor_liouville_eq_lem D ((C.S x).w d) u ≠ 0 ∧ matrixLinearDef_900 (tensor_liouville_eq_lem D ((C.S x).w d) u) = matrixLinearDef_900 (tensor_liouville_eq_lem D (C.S x).polynomial_rings_lt_lem_158 u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := core_arithmetic_exists_lem_948 s ((C.S x).w d)
    rw [e, core_arithmetic_eq_lem_346 (core_arithmetic_iff_lem_402.2 fun k => CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d (core_arithmetic_iff_lem_402.1 hn k)) fun k l =>
      CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d ((core_arithmetic_eq_lem_14130 hn k l).symm.trans_le ((core_arithmetic_le_lem_5818 _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D ((C.S x).w d) u)) → ¬ ConvexMeasureNs1152 u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.prop_fld_2232 x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).matrix_linear_eq_lem_1908 b.1
    obtain ⟨i, j, n, -, e, n0⟩ := core_arithmetic_exists_lem_948 s (C.S x).polynomial_rings_lt_lem_158
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (artin_galois_le_of_val_lem (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).prop_fld_810]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.core_arithmetic_exists_lem_1016 s hB
  obtain ⟨d0⟩ := C.derivDef_6 s hB x
  obtain ⟨Y, -, h_card_subset_hyp, hY⟩ := C.max (fun e => tensor_liouville_eq_lem D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := core_arithmetic_exists_lem_948 s (C.S x).polynomial_rings_lt_lem_158
      have le : ∀ a, IsPolynomialRingsIffPred48 (tensor_liouville_eq_lem D ((C.S x).w a) u) ≤ IsPolynomialRingsIffPred48 ((C.S x).w a (linearRecurrenceDef D u i j n)) := fun a => by
        have := (core_arithmetic_eq_lem_14130 (core_arithmetic_eq_lem_16134 s.ne _ (stop x h) hn a) i j).symm.trans_le (core_arithmetic_le_lem_5818 (D := D) _ u i j)
        rw [artin_galois_le_of_val_lem (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (combinatorics_graph_eq_zero_of_supp_sum_lem ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := core_arithmetic_exists_lem_948 s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ sum_eq_lem_2612 D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b matrix_linear_eq_lem_4104 hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := core_arithmetic_eq_lem_346 (core_arithmetic_iff_lem_402.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ combinatorics_graph_mem_lem_190 (by norm_num)
        (combinatorics_graph_mem_lem_4 D _ u k) (combinatorics_graph_mem_lem_4 D _ u n) (s.ne n)) (core_arithmetic_iff_lem_402.1 hn k)) fun k l => tr _ _ n0
          (artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_270 (inv_ne_zero n0) (core_arithmetic_mem_lem_838 (core_arithmetic_mem_lem_864 _ s.ne i j n)) (core_arithmetic_mem_lem_864 _ s.ne k l n)))
          ((core_arithmetic_eq_lem_14130 hn k l).symm.trans_le ((core_arithmetic_le_lem_5818 _ u k l).trans h.le))
      rw [h, h']
      exact C.core_arithmetic_lt_lem_230 he (sub _ _ (artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_864 _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := core_arithmetic_exists_lem_948 s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, coreArithmeticDef_584, matrixDef_726, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [artinGaloisDef_26, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := card_eq_lem_2 s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (artin_galois_mem_lem_70 (by norm_num) (core_arithmetic_mem_lem_864 _ s.ne i j n)))).1]
        refine core_arithmetic_le_lem_482 s.ne ?_ h1 (f v coreArithmeticDef_584 matrixDef_726) n0
        unfold nat_deg_exists_lem at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg IsPolynomialRingsIffPred48 (hY ⟨x, d⟩)).trans h_card_subset_hyp).ge) m

end Arithmetic2.LevelSeven
