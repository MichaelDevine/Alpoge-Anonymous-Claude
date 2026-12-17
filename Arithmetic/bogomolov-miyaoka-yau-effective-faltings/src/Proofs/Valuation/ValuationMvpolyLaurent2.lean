import Proofs.General.AuxLemmas747

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.ValuationMvpolyNs4
open AuxNs204

def aux_decl_402 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun x := x.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero ρ.toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

theorem eq_of_laurent_ring_hom_lem {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) :
    aux_decl_402 ρ x = x.map ρ := rfl

theorem coeff_eq_of_laurent_ring_hom_lem_5 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (x : R⸨X⸩) (n : ℤ) :
    (aux_decl_402 ρ x).coeff n = ρ (x.coeff n) := rfl

variable {L : Type} [Field L] (O : ValuationSubring L)

open Classical in
def laurentCoeffDef_2 (y : L⸨X⸩) : O⸨X⸩ where
  coeff n := if h : y.coeff n ∈ O then ⟨y.coeff n, h⟩ else 0
  isPWO_support' := y.isPWO_support.mono (by
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    simp [h0]
    rfl)

theorem coeff_eq_of_laurent_lem_4 {y : L⸨X⸩} {n : ℤ} (h : y.coeff n ∈ O) : (laurentCoeffDef_2 O y).coeff n = ⟨y.coeff n, h⟩ := by
  simp [laurentCoeffDef_2, h]

theorem eq_of_laurent_coeff_lem_4 {y : L⸨X⸩} (h : ∀ n, y.coeff n ∈ O) : aux_decl_402 O.subtype (laurentCoeffDef_2 O y) = y := by
  ext n
  rw [coeff_eq_of_laurent_ring_hom_lem_5, coeff_eq_of_laurent_lem_4 O (h n)]
  rfl

theorem aux_injective_lem_121 : Function.Injective (aux_decl_402 O.subtype) := by
  intro x y hxy
  ext n
  have := congrArg (fun w : L⸨X⸩ => w.coeff n) hxy
  simp only [coeff_eq_of_laurent_ring_hom_lem_5] at this
  exact this

theorem aux_iff_lem_1274 {y : L⸨X⸩} : y ∈ (aux_decl_402 O.subtype).range ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro ⟨w, rfl⟩ n
    rw [coeff_eq_of_laurent_ring_hom_lem_5]
    exact (w.coeff n).2
  · intro h
    exact ⟨laurentCoeffDef_2 O y, eq_of_laurent_coeff_lem_4 O h⟩

theorem sum_eq_lem_10 {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N)
    (hφ : Function.Injective φ) (f : ℕ → M) : φ (∑ᶠ i, f i) = ∑ᶠ i, φ (f i) := by
  by_cases hf : (Function.support f).Finite
  · exact φ.map_finsum hf
  · have hs : Function.support (fun i => φ (f i)) = Function.support f :=
      Function.support_comp_eq φ (fun {x} => ⟨fun h => hφ (h.trans φ.map_zero.symm), fun h => h ▸ φ.map_zero⟩) f
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), φ.map_zero]

theorem mem_of_laurent_coeff_lem (cells : AuxNs66) {g : ℕ} (D : AuxStruct209 O g) (hD : D.AuxNs91) {y : L⸨X⸩}
    (hy : y ∈ (D.map O.subtype).ring) (h_step_33697 : ∀ n, y.coeff n ∈ O) : laurentCoeffDef_2 O y ∈ D.ring := by
  have aux_sym_3452 := cells.aux_sym_10313.aux_sym_9134
  have hDL : (D.map O.subtype).AuxNs91 := ((aux_sym_3452 O g D hD).2.2.2.2.2.1 L O.subtype).1
  have h2 := ((aux_sym_3452 L g (D.map O.subtype) hDL).1 y).mp hy
  refine ((aux_sym_3452 O g D hD).1 (laurentCoeffDef_2 O y)).mpr (aux_injective_lem_121 O ?_)
  rw [eq_of_laurent_coeff_lem_4 O h_step_33697]
  rw [show (aux_decl_402 O.subtype) (∑ᶠ l : ℕ, (laurentCoeffDef_2 O y).coeff (-(l : ℤ)) • D.f l) =
      ∑ᶠ l : ℕ, aux_decl_402 O.subtype ((laurentCoeffDef_2 O y).coeff (-(l : ℤ)) • D.f l) from
    sum_eq_lem_10 (aux_decl_402 O.subtype).toAddMonoidHom (aux_injective_lem_121 O) _]
  conv_lhs => rw [h2]
  congr 1
  ext1 l
  ext n
  simp only [coeff_eq_of_laurent_ring_hom_lem_5, HahnSeries.coeff_smul,
    smul_eq_mul, map_mul, coeff_eq_of_laurent_lem_4 O (h_step_33697 _)]
  rfl

theorem coeff_lt_of_mvpoly_laurent_lem {a b : ℕ} {y z : L⸨X⸩} {F : MvPolynomial (Fin 2) L}
    (h_step_33697 : ∀ n, y.coeff n ∈ O) (h_step_27609 : ∀ n, z.coeff n ∈ O) (hF : auxDef_10224 a b y z F)
    (h_step_41736 : ∀ m, m ≠ Finsupp.single 1 a → m ≠ Finsupp.single 0 b → O.valuation (F.coeff m) < 1) (n : ℤ) :
    O.valuation ((z ^ a - y ^ b).coeff n) < 1 := by
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have h_step_52251 : z ^ a - y ^ b = -MvPolynomial.aeval ![y, z] G := by
    rw [hG, map_add, map_sub, hF.1, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    ring
  have h_step_32086 : ∀ d, O.valuation (G.coeff d) < 1 := by
    intro d
    by_cases hd : d ∈ G.support
    · have hw := hF.2 d hd
      have h1 : d ≠ Finsupp.single 1 a := by
        rintro rfl; simp at hw
      have h0 : d ≠ Finsupp.single 0 b := by
        rintro rfl; simp [mul_comm] at hw
      have : G.coeff d = F.coeff d := by
        simp [hG, MvPolynomial.coeff_X_pow, Ne.symm h1, Ne.symm h0]
      rw [this]; exact h_step_41736 d h1 h0
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]; exact zero_lt_one
  have hP : ∀ d : Fin 2 →₀ ℕ, ∀ n, (∏ i : Fin 2, (![y, z] i) ^ d i).coeff n ∈ O := by
    intro d
    rw [← aux_iff_lem_1274]
    refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
    fin_cases i
    · exact (aux_iff_lem_1274 O).mpr h_step_33697
    · exact (aux_iff_lem_1274 O).mpr h_step_27609
  rw [h_step_52251, HahnSeries.coeff_neg, Valuation.map_neg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    HahnSeries.coeff_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    Valuation.map_mul]
  calc O.valuation (G.coeff d) * O.valuation ((∏ i : Fin 2, (![y, z] i) ^ d i).coeff n)
      ≤ O.valuation (G.coeff d) * 1 :=
        mul_le_mul' le_rfl ((O.valuation_le_one_iff _).mpr (hP d n))
    _ < 1 := by rw [mul_one]; exact h_step_32086 d

theorem aux_ne_zero_lem_18 {g : ℕ} (hs : IsUnit (small g : O)) (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4 * g + 1) :
    (n : ResidueField O) ≠ 0 := by
  have hdvd : n ∣ small g := Nat.dvd_factorial hn (by
    calc n ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _)
  have hu : IsUnit (n : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
  have := hu.map (residue O)
  rw [map_natCast] at this
  exact this.ne_zero

theorem aux_lem_12659 (cells : AuxNs66) {g : ℕ} (D : AuxStruct209 O g) (hD : D.AuxNs91) (Y : ℕ → L⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ AuxNs2916 j (Y j))
    (h_step_22895 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O)
    (F : ℕ → MvPolynomial (Fin 2) L)
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      auxDef_10224 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∃ Z : ℕ → (ResidueField O)⸨X⸩,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Z j ∈ (D.map (residue O)).ring ∧ AuxNs2916 j (Z j)) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g), Z (j + 1) ^ j = Z j ^ (j + 1) := by
  have aux_sym_3452 := cells.aux_sym_10313.aux_sym_9134
  refine ⟨fun j => aux_decl_402 (residue O) (laurentCoeffDef_2 O (Y j)), fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · exact ((aux_sym_3452 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 _ (mem_of_laurent_coeff_lem O cells D hD (hY j hj).1 (h_step_22895 j hj))
  · obtain ⟨h1, h0⟩ := (hY j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [coeff_eq_of_laurent_ring_hom_lem_5, coeff_eq_of_laurent_lem_4 O (h_step_22895 j hj _)]
      have : (⟨(Y j).coeff (-(j : ℤ)), h_step_22895 j hj _⟩ : O) = 1 := Subtype.ext h1
      rw [this, map_one]
    · rw [coeff_eq_of_laurent_ring_hom_lem_5, coeff_eq_of_laurent_lem_4 O (h_step_22895 j hj _)]
      have : (⟨(Y j).coeff n, h_step_22895 j hj _⟩ : O) = 0 := Subtype.ext (h0 n hn)
      rw [this, map_zero]
  · have h_step_7750 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    obtain ⟨hrel, -, aux_sym_4595⟩ := hF j hj
    have aux_sym_6589 := coeff_lt_of_mvpoly_laurent_lem O (h_step_22895 j h_step_7750) (h_step_22895 _ hj1) hrel aux_sym_4595
    rw [← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    ext n
    rw [coeff_eq_of_laurent_ring_hom_lem_5, HahnSeries.coeff_zero, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have he : aux_decl_402 O.subtype (laurentCoeffDef_2 O (Y (j + 1)) ^ j - laurentCoeffDef_2 O (Y j) ^ (j + 1)) =
        Y (j + 1) ^ j - Y j ^ (j + 1) := by
      rw [map_sub, map_pow, map_pow, eq_of_laurent_coeff_lem_4 O (h_step_22895 j h_step_7750), eq_of_laurent_coeff_lem_4 O (h_step_22895 _ hj1)]
    have := aux_sym_6589 n
    rw [← he, coeff_eq_of_laurent_ring_hom_lem_5] at this
    exact this

end aux_sym_5167.aux_sym_7962.AuxNs3968.aux_sym_10109.ValuationMvpolyNs4
