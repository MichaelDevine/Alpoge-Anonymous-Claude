import Proofs.Valuation.ValuationMatrixRingHomEq
import Proofs.NumberField.NumberFieldMvpolyMatrix118
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe2

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_6397
open Matrix aux_sym_9078 aux_sym_9078.aux_sym_6397 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 aux_sym_4569)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma aux_lem_739 {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma aux_mem_lem_1316 {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (AuxNs196 G ℚ)) (A : AuxNs196 G ℤ)
    (h : ∀ n, ∃ B, aux_sym_345 B ∈ U ∧ AuxNs1940 (l ^ n) A B) : aux_sym_345 A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := aux_lem_739 fun i j => φ (single i j 1)
  have k : ∀ C : AuxNs196 G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (aux_sym_345 C) := fun C => by
    rw [matrix_eq_sum_single (aux_sym_345 C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (aux_sym_345 C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [aux_sym_345], map_smul, smul_eq_mul]; ring
  have aux_sym_5822 := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at aux_sym_5822
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := aux_sym_4059.1 e
  have b : φ (aux_sym_345 B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (aux_sym_5822.symm.trans Int.cast_zero)
  rw [aux_eq_lem_7101, aux_eq_lem_8133, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at aux_sym_5822
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, aux_sym_5822⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def aux_sym_2730 (g : ℕ) (S : AuxNs4330 r ℤ) : AuxNs196 (g + r) ℤ := reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma sum_eq_lem_56 (S : AuxNs4330 r ℤ) (x : AuxStruct24 (g + r)) : aux_sym_2730 g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (aux_sym_2730 g S *ᵥ x) (aux_sym_7858 g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (aux_sym_7858 g r q) := fun p => by
    change ∑ q, aux_sym_2730 g S (aux_sym_7858 g r p) q * x q = _
    rw [← (aux_sym_7858 g r).sum_comp]; simp [aux_sym_2730]
  refine aux_eq_lem_5151 ?_ ?_ ?_
  · simp only [map_sum, map_smul, aux_lem_12510, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, aux_eq_lem_1279]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, aux_eq_zero_lem_1694, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma aux_eq_lem_14492 (S : AuxNs4330 r ℤ) (x y : AuxStruct24 (g + r)) : aux_sym_251 (aux_sym_2730 g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [aux_sym_1297, sum_eq_lem_56]
  simp only [map_sum, map_smul, aux_lem_12510, aux_eq_zero_lem_1694, aux_eq_lem_1279, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', aux_eq_zero_lem_1293, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma aux_eq_lem_4698 {S : AuxNs4330 r ℤ} {κ : AuxNs4330 r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    aux_sym_345 (aux_sym_2730 g S) = (d : ℚ) • aux_sym_241 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (aux_sym_7858 g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (aux_sym_7858 g r).surjective q <;>
    simp [aux_sym_345, aux_sym_2730, aux_sym_241, aux_sym_7739, h]
lemma aux_sym_3752 {G : ℕ} (N : AuxNs196 G ℤ) (x y : AuxStruct24 G) :
    aux_sym_251 (N *ᵥ x) y + aux_sym_251 x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [aux_sym_251, aux_sym_251, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma aux_sym_1743 (p : aux_sym_6975 (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = aux_sym_7858 g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (aux_sym_7858 g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma aux_sym_382 {L : ℤ} (c2 : IsCoprime L 2) {N : AuxNs196 (g + r) ℤ} (h1 : ∀ x y, L ∣ aux_sym_251 (N *ᵥ x) y - aux_sym_251 (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = aux_sym_6534 o → L ∣ aux_sym_251 (N *ᵥ x) x) (i p : aux_sym_6975 (g + r)) : L ∣ N i p := by
  have one : ∀ p : aux_sym_6975 (g + r), ∃ o, wt (Pi.single p 1 : AuxStruct24 (g + r)) = aux_sym_6534 o := fun p => by
    rcases aux_sym_1743 p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := aux_eq_lem_10087 j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ aux_sym_251 (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨h_step_39265, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : AuxStruct24 (g + r)) = aux_sym_6534 o := by
      rw [map_add]
      rcases aux_sym_1743 p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases aux_sym_1743 q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := aux_eq_lem_4948 (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, aux_eq_lem_9358, aux_eq_lem_2747, aux_eq_lem_2747] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := aux_lem_24424 (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [aux_sym_251]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← aux_eq_lem_10861, aux_sym_251, single_one_dotProduct] at this) i
  simpa using this
lemma aux_sym_7408 {T : aux_sym_3628 (g + r)} (h : (aux_sym_7649 T).det ≠ 0) (j : Fin r) : aux_sym_8744 T *ᵥ low ℂ g j ≠ 0 := by
  have e : aux_sym_7649 T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [aux_sym_7649]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : AuxNs196 (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, aux_sym_8744, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem aux_sym_10288 (sys : auxDef_1105) (aux_sym_9385 : numberFieldPrimeComplexDef_2) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) : complexDef_564 := by
  intro g M lw r T k _ y O π c κ a aux_sym_8060 h_step_51333 aux_sym_10007 h_step_36118 h_step_47251 sym aux_sym_4537 aux_sym_6589
  obtain ⟨d, d0, S, hS⟩ := aux_lem_739 κ
  have aux_sym_10281 : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ aux_sym_10281 (aux_sym_241 0 0 0 κ), ← aux_eq_lem_4698 hS]
  refine (aux_sym_2832.aux_decl_364 T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [aux_eq_lem_4698 (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := aux_sym_8060.1
  have h_step_50479 : (π : ℂ) ≠ 0 := by exact_mod_cast h_step_47251
  have h_step_34131 := (Valuation.ne_zero_iff O.valuation).2 h_step_50479
  have n0 : aux_sym_2832.co M T (none, c none) ≠ 0 := fun e => by
    have := (aux_sym_6589 ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ h_step_34131 this.symm
  have aux_sym_7789 := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', h_step_15108, hκ, v2, -, -⟩ := aux_sym_5807 (L := 1) (O := O) lw.1 (by simpa using h_step_51333)
  have h_step_22784 : ∀ o c', O.valuation (complexDef_371 (c none) T (o, c')) ≤ O.valuation (complexDef_371 (c none) T (o, c o)) := fun o c' => by
    simp only [complexDef_371, F.aux_sym_138, map_div₀]; exact (div_le_div_iff_of_pos_right aux_sym_7789).2 (aux_sym_4537 o c')
  have one : O.valuation (complexDef_371 (c none) T (none, c none)) = 1 := by rw [complexDef_371, F.aux_sym_138, div_self n0, map_one]
  have G := aux_lem_2084 O.valuation sys hT n0 hκ h_step_15108 (fun c' => (h_step_22784 none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := aux_sym_10007 b
    refine ⟨c', h1, le_antisymm ((h_step_22784 none c').trans one.le) ?_⟩
    rw [complexDef_371, F.aux_sym_138, map_div₀, one_le_div₀ aux_sym_7789]; exact h2 _
  have hv' : ∀ o : aux_sym_6554 r, ∃ j : ℤ, O.valuation (complexDef_371 (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      aux_sym_6534 o ⬝ᵥ S *ᵥ aux_sym_6534 o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (aux_sym_6589 o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (aux_sym_6589 o).1]
      simp only [aux_sym_7848, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, aux_eq_lem_12499, Finset.mul_sum, aux_sym_317,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_8567 : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := aux_ne_zero_lem_712 O (of_complex_lem_325 k π.2) h_step_50479 h_step_36118
  obtain ⟨u, E⟩ := aux_lem_14775 (O.comap (algebraMap k ℂ)) p0 (by rw [comap_iff_of_ring_hom_lem_22]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (comap_iff_of_ring_hom_lem_22 O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 h_step_47251
    have := (lt π).1 h_step_36118
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have aux_sym_2124 : O.valuation (l : ℂ) = 1 := le_antisymm (aux_sym_7145 _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (of_valuation_prime_lem_4 _ lp c vp); omega)
  have aux_sym_9307 : ∀ A : AuxNs196 (g + r) ℤ, aux_sym_345 A ∈ aux_sym_10014 ⊥ T → aux_sym_345 (aux_sym_2730 g S * A - A * aux_sym_2730 g S) ∈ aux_sym_10014 ⊥ T := fun A hA =>
    aux_mem_lem_1316 lp.one_lt (aux_sym_10014 ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨aux_sym_1545, -⟩, aux_sym_10648, hq⟩ := aux_sym_9385 g r M lw (c none) T k y ⊥ l n a₁ O π ϖ aux_sym_8060 n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, h_step_51333, aux_sym_2124, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (comap_lem_5 O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using exp_le_lem_148 ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (comap_iff_of_ring_hom_lem O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs aux_sym_1545 aux_sym_10648 hq lo ⊢
      have h_step_43083 := lo.pos.ne'
      obtain ⟨h_step_54266, h_step_20930⟩ := aux_lem_32302 sys h_step_43083 hT n0
      obtain ⟨ψ, t⟩ := h_step_54266.aux_decl_176 O.valuation h_step_20930 (by omega) v2
      obtain ⟨C, hC⟩ := (aux_sym_4059 (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact aux_sym_1545 i j
      have z := aux_sym_382 (L := L) (N := d • N + s • aux_sym_2730 g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := aux_sym_3752 N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, aux_eq_lem_10861 (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, aux_sym_8567, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, aux_eq_lem_9358, aux_eq_lem_6916, aux_eq_lem_14492]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', aux_sym_1771, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.aux_eq_lem_16482 (by omega) (aux_eq_lem_558 _ sys hT n0 v2 G h_step_43083 t) (b := (4 : ℤ) • aux_sym_8790 g (aux_sym_6534 o))
              (by rw [map_smul, map_smul, aux_eq_lem_13966, hx]), aux_eq_lem_11204 _ sys hT n0 hκ h_step_15108 v2 G h_step_43083 t o _ (h_step_22784 o), aux_sym_7167]⟩
          obtain ⟨w, hw⟩ := aux_sym_1771.symm.dvd_of_dvd_mul_left (z := s * j - aux_sym_251 (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, aux_eq_lem_9358, aux_eq_lem_6916, aux_eq_lem_14492, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * aux_sym_4350⟩
      obtain ⟨Z, aux_sym_5944⟩ := (aux_sym_4059 (N := L) (A := d • N + s • aux_sym_2730 g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := aux_sym_10648 A hA
      obtain ⟨Y, hY⟩ := aux_sym_4059.1 e
      obtain ⟨α, β, aux_sym_1303⟩ := cs
      refine ⟨(-(α * d)) • B, aux_eq_lem_8133 _ B ▸ (aux_sym_10014 ⊥ T).smul_mem _ hB,
        aux_sym_4059.2 ⟨α • (Z * A - A * Z - d • Y) + β • (aux_sym_2730 g S * A - A * aux_sym_2730 g S), ?_⟩⟩
      have h1 := congrArg (· * A) aux_sym_5944
      have h2 := congrArg (A * ·) aux_sym_5944
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (aux_sym_2730 g S * A - A * aux_sym_2730 g S)) aux_sym_1303
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((aux_sym_8362 g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ aux_sym_2832.aux_decl_364 T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine aux_sym_7408 (aux_sym_3185 g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, aux_sym_2832.toC] using this
  obtain ⟨e, e0, A, hA⟩ := aux_lem_739 A'
  have eA : aux_sym_345 A = (e : ℚ) • A' := by ext i j; exact hA i j
  have aux_sym_7235 : aux_sym_345 A ∈ aux_sym_2832.aux_decl_364 T := eA ▸ (aux_sym_2832.aux_decl_364 T).smul_mem _ hA'
  obtain ⟨aux_sym_1116, t, ht⟩ := adm.2.1 _ aux_sym_7235
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, aux_sym_345] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, aux_sym_345, Pi.single_apply] using congrFun (ht j) i)
  have aux_sym_2003 : ∀ X : AuxNs196 (g + r) ℤ, aux_sym_345 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change aux_sym_345 _ = aux_sym_345 _
      have aux_sym_4775 : aux_sym_345 (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
      rw [aux_sym_2003, aux_sym_2003, map_add, map_mul, map_mul, map_zero, ← aux_sym_2003 (J _ _), aux_sym_4775]; exact aux_sym_1116)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := aux_sym_3752 A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, aux_eq_lem_12349] at this
    simp only [aux_sym_1297, aux_lem_12510, aux_eq_zero_lem_1694, aux_eq_lem_1279, aux_eq_zero_lem_278, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have aux_sym_1028 : aux_sym_2730 g S * A - A * aux_sym_2730 g S = (-(2 * t)) • aux_sym_2730 g S := ext_iff_mulVec.2 fun x => by
    have aux_sym_8407 : A *ᵥ (aux_sym_2730 g S *ᵥ x) = t • aux_sym_2730 g S *ᵥ x := by
      simp only [sum_eq_lem_56, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have aux_sym_6691 : aux_sym_2730 g S *ᵥ (A *ᵥ x) = (-t) • aux_sym_2730 g S *ᵥ x := by
      simp only [sum_eq_lem_56, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_8407, aux_sym_6691, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), aux_sym_345 (aux_sym_2730 g S * A - A * aux_sym_2730 g S) ∈ 𝔥 → aux_sym_345 (aux_sym_2730 g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [aux_sym_1028, aux_eq_lem_8133, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : aux_sym_2974 ⊥ T = aux_sym_2832.aux_decl_364 T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have aux_sym_5336 := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (aux_sym_9307 A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(aux_sym_2974 ⊥ T).le_normalizer (mu.ge aux_sym_7235), LieSubalgebra.subset_lieSpan (adm.2.1 _ aux_sym_7235)⟩)))).1
  rw [mu] at aux_sym_5336
  refine back _ ?_
  rw [aux_sym_2003, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 aux_sym_5336 _ aux_sym_7235

end aux_sym_2832.aux_sym_6397
