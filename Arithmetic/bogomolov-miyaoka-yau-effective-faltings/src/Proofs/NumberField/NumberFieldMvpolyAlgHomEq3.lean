module
public import Proofs.NumberField.NumberFieldMvpolyAevalMem
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq22

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

section Values
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private theorem aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_eq_lem_1755 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [aux_sym_6400 z (z.A.mul_mem ha hc), aux_sym_6400 z ha, aux_sym_6400 z hc, ← map_mul]
  rfl

private theorem aux_eq_lem_14377 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [aux_sym_6400 z (z.A.pow_mem ha n), aux_sym_6400 z ha, ← map_pow]
  rfl

private theorem aux_eq_zero_lem_1280 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem aux_le_lem_6386 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ aux_decl_754 w S := by
  unfold aux_decl_754
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem ne_zero_of_number_field_lem_3 (hG : aux_sym_8606 G) (h_step_43910 : AuxNs228.algHomDef_74 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : auxDef_5547 P m k u f) (aux_sym_2965 : AuxNs302 P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.aux_sym_10671 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          aux_decl_754 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, aux_sym_9536 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    aux_mem_lem_1526 z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.coord b).1 (aux_sym_2965.coord b).2 (P.x_ne b)
  have h_step_16077 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.aux_sym_10671 (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := aux_ne_zero_lem_705 hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.aux_sym_10671 (u ∘ I'.1))))
  have aux_sym_5952 := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.jac I I).1 (aux_sym_2965.jac I I).2.1 hI0
  have h_step_15765 : 0 < w (z.val (P.aux_sym_10671 (u ∘ I))) := w.pos aux_sym_5952.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, aux_eq_zero_lem_1280, map_zero, mul_zero]
    exact mul_nonneg (aux_le_lem_6386 w _) (by positivity)
  have hf := aux_ne_zero_lem_179 z hG hz (aux_sym_2965.sec i).1 (aux_sym_2965.sec i).2 hfi
  have h_step_34814 : 0 < w (z.val (f i)) := w.pos hf.2
  let E : AuxNs1828 := auxDef_3148 P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.aux_sym_10671 (u ∘ I'.1) / P.aux_sym_10671 (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have h_step_31628 : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := aux_sym_2965.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have aux_sym_8343 : E.AuxStruct302 g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [aux_sym_2965.ratio i' b, (aux_sym_2965.jac I I'.1).2.2]
  have hfc : E.AuxStruct302 g₁ c := by
    refine ⟨hτ, ?_, fun _ => aux_sym_2965.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have aux_sym_1515 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let h_step_47882 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have h_step_38679 : ∀ q : ℚ, (q : P.K) ∈ h_step_47882 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_step_47882 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.aux_sym_10671 (u ∘ I') ≠ 0 →
        P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I) ∈ h_step_47882 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (aux_mem_lem_1859 hF h_step_47882 h_step_38679 b hb₀ I hI0 hI₀ i)
    refine ⟨(), aux_le_lem_5722 O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have h_step_12597 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, aux_eq_lem_1755 z (hgen (aux_sym_2965.coord i').1) (hgen (aux_sym_2965.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_step_16077).2 (hb i')
    · change w (z.val (P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, aux_eq_lem_1755 z (hgen (aux_sym_2965.jac I' I').1) (hgen (aux_sym_2965.jac I I).2.1), aux_sym_5952.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_step_15765).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, h_step_38016, l, hN'⟩ := h_step_43910 E g₁ _ Unit a c aux_sym_8343 hfc aux_sym_1515 F z w hz h_step_12597
  refine ⟨N', h_step_38016, hN'le, ?_⟩
  have hxA := hgen (aux_sym_2965.coord b).1
  have h_step_46070 := hgen (aux_sym_2965.jac I I).1
  have hN2 :
      w (N' : F) ≤ aux_decl_754 w (G g₁) * w (z.val (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.aux_sym_10671 (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, aux_eq_lem_1755 z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem h_step_46070 m))
      (hgen (aux_sym_2965.sec i).2), aux_eq_lem_1755 z (z.A.pow_mem hxA k) (z.A.pow_mem h_step_46070 m),
      aux_eq_lem_14377 z hxA, aux_eq_lem_14377 z h_step_46070, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ aux_decl_754 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 h_step_34814.le
    _ = aux_decl_754 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.aux_sym_10671 (u ∘ I))) ^ m) := by
      field_simp

end aux_sym_5167.AuxNs890.AuxNs1452
