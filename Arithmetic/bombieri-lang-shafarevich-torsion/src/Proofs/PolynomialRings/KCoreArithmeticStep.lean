import Proofs.PolynomialRings.KPolynomialRingsLePart2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {ξ η : Fin N → Ω} {P P' : PolynomialRingsNs756 N} {k k' : ℕ} {S : Set (BinaryPolynomial N)}
def CoreArithmeticStepNs2 (ξ η : Fin N → Ω) (k : ℕ) (P : PolynomialRingsNs756 N) : Prop := ∃ q : BinaryPolynomial N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem CoreArithmeticStepNs2.mono (h : CoreArithmeticStepNs2 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : CoreArithmeticStepNs2 ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem CoreArithmeticStepNs2.core_arithmetic_eq_lem_264 (h : CoreArithmeticStepNs2 ξ η k P) (h' : CoreArithmeticStepNs2 ξ η k' P') : CoreArithmeticStepNs2 ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem polynomial_rings_le_lem_1598 (x y : Fin N → Ω) (q : BinaryPolynomial N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem polynomial_rings_le_lem_1514 {Ω' : Type} [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] {a b : Fin N → Ω'}
    (h : polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)) : polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim η ξ) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim b a) :=
  fun q hq => (polynomial_rings_le_lem_1598 a b q).symm.trans (h ((polynomial_rings_le_lem_1598 ξ η q).trans hq))
theorem CoreArithmeticStepNs2.swap (h : CoreArithmeticStepNs2 ξ η k P) : CoreArithmeticStepNs2 η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (polynomial_rings_le_lem_1598 _ _ q).trans_ne b,
    fun x y i n => c y x (polynomial_rings_le_lem_1514 i) ((polynomial_rings_le_lem_1598 x y q).symm.trans_ne n)⟩
theorem ArtinGaloisNs1940.swap (h : ArtinGaloisNs1940 ξ η k P) : ArtinGaloisNs1940 η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((polynomial_rings_le_lem_1598 _ _ q).trans_ne n)
  ⟨b, a, p, polynomial_rings_le_lem_1514 i, (polynomial_rings_le_lem_1598 a b q).symm.trans_ne r⟩
theorem tot_deg_ne_zero_lem_6 {B : PolynomialRingsNs244 N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : CoreArithmeticStepNs2 ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (polynomial_rings_le_lem_1598 _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ artin_galois_le_lem_384 l Sum.swap)
    rwa [artinGaloisDef_56, Sum.swap_rightInverse.surjective.range_comp z, artinGaloisDef_56, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem matrix_linear_iff_lem_120 (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem core_arithmetic_le_lem_14 (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem PolynomialRingsNs216.polynomial_rings_eq_lem_882 (h : PolynomialRingsNs216 S N) (i : CoreArithmeticNs146 ξ) (o : ArtinGaloisNs2186 S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((ncard_iff_lem.1 i).trans (card_ncard_le_lem_4 ((matrix_linear_iff_lem_120 ξ η).trans (polynomial_rings_iff_lem_288 _))))
theorem PolynomialRingsNs216.eq [IsAlgClosed Ω] (h : PolynomialRingsNs216 S N) (i : CoreArithmeticNs146 ξ) (j : CoreArithmeticNs146 η) (o : ArtinGaloisNs2186 S (Sum.elim ξ η)) :
    core_arithmetic_eq_lem_154 (range η) = core_arithmetic_eq_lem_154 (range ξ) :=
  (artin_galois_subset_lem_14 ((core_arithmetic_le_lem_14 ξ η).trans (artin_galois_subset_lem_12 i (matrix_linear_iff_lem_120 ξ η) (h Ω ξ η i o)))).antisymm
    (artin_galois_subset_lem_14 ((matrix_linear_iff_lem_120 ξ η).trans (artin_galois_subset_lem_12 j (core_arithmetic_le_lem_14 ξ η) (h Ω ξ η i o))))
def card_abs_prod_le_lem (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem polynomial_rings_eq_lem_7010 (z : Fin 4 × Fin N → Ω) (i j) (q : BinaryPolynomial N) :
    aeval z (rename (card_abs_prod_le_lem i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, card_abs_prod_le_lem, Sum.comp_elim]
def PolynomialRingsNs136 (S : Set (BinaryPolynomial N)) : Set (MvPolynomial (Fin 4 × Fin N) ArtinGaloisStruct462) :=
  rename (card_abs_prod_le_lem 0 1) '' S ∪ (rename (card_abs_prod_le_lem 2 1) '' S ∪ rename (card_abs_prod_le_lem 2 3) '' S)
theorem polynomial_rings_iff_lem_458 {z : Fin 4 × Fin N → Ω} : ArtinGaloisNs2186 (PolynomialRingsNs136 S) z ↔ ArtinGaloisNs2186 S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    ArtinGaloisNs2186 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ ArtinGaloisNs2186 S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [ArtinGaloisNs2186, PolynomialRingsNs136, mem_union, or_imp, forall_and, forall_mem_image, polynomial_rings_eq_lem_7010]
theorem tot_deg_abs_lt_lem {T : ℕ} (d : PolynomialRingsLemmasNs S T) : PolynomialRingsLemmasNs (PolynomialRingsNs136 S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem polynomial_rings_subset_lem_10 [IsAlgClosed Ω] (h : PolynomialRingsNs216 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, CoreArithmeticNs146 (z ∘ Prod.mk s)) (o : ArtinGaloisNs2186 (PolynomialRingsNs136 S) z) (t : Fin 4) :
    range z ⊆ core_arithmetic_eq_lem_154 (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := polynomial_rings_iff_lem_458.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, core_arithmetic_eq_lem_154 (range (z ∘ Prod.mk s)) = core_arithmetic_eq_lem_154 (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact polynomial_rings_iff_lem_288 _ ⟨l, rfl⟩
theorem polynomial_rings_le_lem_1808 (h : PolynomialRingsNs216 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, CoreArithmeticNs146 (z ∘ Prod.mk s)) (o : ArtinGaloisNs2186 (PolynomialRingsNs136 S) z) : Top (PolynomialRingsNs136 S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (card_ncard_le_lem_4 (polynomial_rings_subset_lem_10 h (fun s => artin_galois_prop_lem_362 l _ (i s)) o' 0)).trans ((card_ncard_iff_lem _).trans
    ((by simpa using ncard_iff_lem.1 (i 0) : _ ≤ artinGaloisDef_56 ArtinGaloisStruct462 (z ∘ Prod.mk 0)).trans
      (card_ncard_le_lem_4 ((range_comp_subset_range _ _).trans (polynomial_rings_iff_lem_288 _)))))⟩
def polynomialRingsDef_754 (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem polynomial_rings_le_lem_910 {x y x' y' : Fin N → Ω} (a : CoreArithmeticNs146 x) (b : CoreArithmeticNs146 y) (c : CoreArithmeticNs146 x') (d : CoreArithmeticNs146 y') (s) : CoreArithmeticNs146 (polynomialRingsDef_754 x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem mvpoly_poly_ne_zero_lem_82 {ι : Type} {z : ι → Ω} (h : CoreArithmeticNs146 z) (a : ι → ArtinGaloisStruct462) : polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem polynomial_rings_exists_of_mvpoly_poly_lem_62 {ι : Type} {z : ι → Ω} {q : MvPolynomial ι ArtinGaloisStruct462} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem tot_deg_exists_lem (int : MvpolyPolyTotDegStruct20) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → ArtinGaloisStruct462) → Prop) (P₁ P₂ P₃ : PolynomialRingsNs756 N), 2 ≤ T → PolynomialRingsLemmasNs S T → K + K + K + k ≤ T → PolynomialRingsNs216 S N →
    CoreArithmeticNs146 x → CoreArithmeticNs146 y → CoreArithmeticNs146 x' → CoreArithmeticNs146 y' → ArtinGaloisNs2186 S (Sum.elim x y) → ArtinGaloisNs2186 S (Sum.elim x' y) → ArtinGaloisNs2186 S (Sum.elim x' y') → CoreArithmeticStepNs2 x y K P₁ →
    CoreArithmeticStepNs2 x' y K P₂ → CoreArithmeticStepNs2 x' y' K P₃ → (∀ ρ : PolynomialRingsNs244 N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      ArtinGaloisNs1940 x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l core_arithmetic_eq_lem_15176 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 ⟨q₁, a1, mvpoly_poly_eq_lem_1986, c1⟩ ⟨q₂, a2, polynomial_rings_eq_lem_4406, c2⟩
      ⟨q₃, a3, polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_12938⟩ gen q polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690 => by
  have o : ArtinGaloisNs2186 (PolynomialRingsNs136 S) (polynomialRingsDef_754 x y x' y') := polynomial_rings_iff_lem_458.2 ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩
  have i := polynomial_rings_le_lem_910 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792
  have mvpolyPolyIdealDef_142 := fun s t (q : BinaryPolynomial N) => totalDegree_rename_le (card_abs_prod_le_lem s t) q
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (card_abs_prod_le_lem 0 1) q₁ * rename (card_abs_prod_le_lem 2 1) q₂ * rename (card_abs_prod_le_lem 2 3) q₃ * rename (card_abs_prod_le_lem 0 3) q) h (tot_deg_abs_lt_lem d) (polynomial_rings_le_lem_1808 core_arithmetic_eq_lem_15176 i o) (polynomial_rings_subset_lem_10 core_arithmetic_eq_lem_15176 i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((mvpolyPolyIdealDef_142 _ _ _).trans a1) ((mvpolyPolyIdealDef_142 _ _ _).trans a2))) ((mvpolyPolyIdealDef_142 _ _ _).trans a3))) ((mvpolyPolyIdealDef_142 _ _ _).trans polynomial_rings_le_lem_1128))).trans l)
    (by simp only [map_mul, polynomial_rings_eq_lem_7010]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516) polynomial_rings_exists_lem_690)
  obtain ⟨a, ha, n⟩ := gen ρ (polynomial_rings_exists_of_mvpoly_poly_lem_62 r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := mvpoly_poly_exists_lem_142 (mvpoly_poly_ne_zero_lem_82 core_arithmetic_le_lem_4728 a)
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_le_lem_238 O r P m n
  change aeval _ _ ≠ 0 at matrix_linear_ne_zero_lem_38
  simp only [map_mul, polynomial_rings_eq_lem_7010, mul_ne_zero_iff] at matrix_linear_ne_zero_lem_38
  have j := fun s t => P.artin_galois_le_lem_664 (ξ := polynomialRingsDef_754 x y x' y' ∘ Prod.mk s) (η := polynomialRingsDef_754 x y x' y' ∘ Prod.mk t) (fun _ => matrix_linear_mem_lem_1776 _) fun _ => matrix_linear_mem_lem_1776 _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) matrix_linear_ne_zero_lem_38.1.1.1, c2 _ _ (j 2 1) matrix_linear_ne_zero_lem_38.1.1.2, matrix_linear_eq_lem_12938 _ _ (j 2 3) matrix_linear_ne_zero_lem_38.1.2⟩, j 0 3, matrix_linear_ne_zero_lem_38.2⟩
theorem polynomial_rings_le_lem_1218 (ExpStruct28 : IsCardExistsPred134) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (BinaryPolynomial N)) (f f' : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω), ArtinGaloisNs818 f L W U → ArtinGaloisNs818 f' L W U → (mvpoly_poly_tot_deg_ne_zero_lem f' 0 i).d = (mvpoly_poly_tot_deg_ne_zero_lem f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → PolynomialRingsLemmasNs S (W ^ ρ) → Top S (Sum.elim ξ η) → CoreArithmeticNs146 ξ → range η ⊆ core_arithmetic_eq_lem_154 (range ξ) →
    ArtinGaloisNs1940 ξ η (W ^ (2 * i * c)) (fun a b => ConvexMeasureSitesNs2 f 0 i a ∧ ConvexMeasureSitesNs2 f' 0 i b ∧ computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a i) ≤ U ∧ ∀ l, log_height_finrank_eq_lem (abelian_heights_le_lem_94 f' 0 b i l) ≤ h₀) →
      CoreArithmeticStepNs2 ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => ConvexMeasureSitesNs2 f 0 i a ∧ ConvexMeasureSitesNs2 f' 0 i b ∧
        ∀ l, log_height_finrank_eq_lem (abelian_heights_le_lem_94 f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a i)) :=
  (ExpStruct28 N).imp fun c ExpStruct28 S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := convex_measure_eq_lem_7308 h (s.abs_le_lem_1524 l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.IsAnalyticLtPred fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((tot_deg_ne_zero_lem_6 (abs_iff_lem_198.1 o) (s.tot_deg_le_lem_228 l')).swap.core_arithmetic_eq_lem_264 (tot_deg_ne_zero_lem_6 (abs_iff_lem_198.1 o') (s'.tot_deg_le_lem_228 l'))).core_arithmetic_eq_lem_264
    (ExpStruct28 S _ _ Ω ξ η (W ^ ρ) U h₀ (polynomial_rings_le_lem_1244 h r1) ((convex_measure_eq_lem_7308 h le_rfl r2).trans (s.abs_le_lem_1524 l').1) e s.one h0 d t i'
      (fun l => matrix_linear_iff_lem_780.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.polynomial_rings_eq_lem_48 l' p.1, s'.polynomial_rings_eq_lem_48 l' p.2.1, by
        rw [p.1.mvpoly_poly_tot_deg_ne_zero_lem.2, p.2.1.mvpoly_poly_tot_deg_ne_zero_lem.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (core_arithmetic_eq_lem_15122 h (core_arithmetic_eq_lem_15122 h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := abs_iff_lem_198.2 p
  have p' := abs_iff_lem_198.2 p'
  have := q (s.polynomial_rings_eq_lem_48 l' p) (s'.polynomial_rings_eq_lem_48 l' p')
  rw [p.mvpoly_poly_tot_deg_ne_zero_lem.2, p'.mvpoly_poly_tot_deg_ne_zero_lem.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def PolynomialRingsNs748 (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem PolynomialRingsNs748.up {n : ℕ} : ∀ {a b}, PolynomialRingsNs748 T n a b → PolynomialRingsNs748 T (n + 1) a b ∧ ∀ c, T b c → PolynomialRingsNs748 T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem core_arithmetic_mem_lem_4 {a : α} {n : ℕ} (h : {c | PolynomialRingsNs748 T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → PolynomialRingsNs748 T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | PolynomialRingsNs748 T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, PolynomialRingsNs748 T (m + 1) a c ∧ ¬ PolynomialRingsNs748 T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (PolynomialRingsNs748.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end ArtinGaloisNs2890.K
