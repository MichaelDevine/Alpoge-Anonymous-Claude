import Proofs.MatrixLinear.MatrixLinearNs728Abs16
import Proofs.AbelianHeights.CAbelianHeightsEq
import Proofs.PolynomialRings.PolynomialRingsNs568PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs2398MatrixLinearExists
import Proofs.AbelianHeights.PolynomialRingsNs882Lift
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MatrixLinearNs2554.MatrixLinearNs728
open MvPolynomial Sum PolynomialRingsNs1172 PolynomialRingsNs1172.C PolynomialRingsNs1172.C.PolynomialRingsNs568 Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (affineHeight witt_subspace_eq_lem_554 witt_subspace_eq_lem_3438 log_height_abs_eq_zero_lem_2 witt_subspace_le_lem_930)
open Fintype (card)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
noncomputable section
variable {γ ι α β σ : Type} [Fintype γ] [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] {g d δ t n : ℕ} {H : ℝ}
theorem mvpoly_poly_eq_lem {P : PolynomialRingsNs1004 (Option γ)} {c : γ → ArtinGaloisStruct462} (l : card γ ≤ g) (coeffDef_30 : IsArtinGaloisEqPred256 g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeight ![1, c j] ≤ H) {a : ArtinGaloisStruct462}
    (h : P ArtinGaloisStruct462 fun o => o.elim a c) : ∃ b, affineHeight ![1, b] ≤ (T 6 g : ℕ) * H ∧ P ArtinGaloisStruct462 fun o => o.elim b c := by
  by_cases al : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ArtinGaloisStruct462 Ω] (a : Ω),
    P Ω (fun o => o.elim a fun j => algebraMap ArtinGaloisStruct462 Ω (c j)) → IsAlgebraic ArtinGaloisStruct462 a
  · obtain ⟨S, -, s1, s2⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 γ g P c H l coeffDef_30 H1 hc al
    exact ⟨a, s1 _ (s2 _ h), h⟩
  simp only [not_forall] at al
  obtain ⟨Ω, _, _, _, b, p, tr⟩ := al
  obtain ⟨μ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := gen coeffDef_30 c tr
  obtain ⟨m, val_fld_1812⟩ := ArtinGaloisNs2632.poly_ne_zero_of_nat_deg_lem (L := ArtinGaloisStruct462) log_sum_prod_exists_lem (ArtinGaloisNs2632.poly_log_height_deg_le_lem.trans m1.1)
  have u : matrixLinearDef_702 g g + 1 ≤ T 6 g := tensorLiouvilleDef_134 5 0 ((abelian_heights_eq_lem_440 (Le.coreArithmeticDef_56 (j := 0) ((Nat.add_le_add_left (by omega) g).trans
    (core_arithmetic_le_lem_5336 0 _)))).add Le.abelian_heights_le_lem_14)
  exact ⟨_, (abelian_heights_le_lem_656 m).trans (le_trans (by exact_mod_cast (Nat.succ_le_of_lt m.2).trans u)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) H1)), (abelian_heights_eq_lem_2914 ArtinGaloisStruct462 _ val_fld_1812).2 p⟩
theorem polynomial_rings_exists_lem_306 {P : PolynomialRingsNs1004 (γ ⊕ ι)} {c : γ → ArtinGaloisStruct462} (l : card γ + card ι ≤ g) (coeffDef_30 : IsArtinGaloisEqPred256 g P) (H1 : 1 ≤ H) (hc : ∀ j, affineHeight ![1, c j] ≤ H)
    {x : ι → ArtinGaloisStruct462} (polynomialRingsDef_452 : P ArtinGaloisStruct462 (Sum.elim c x)) : ∃ y, P ArtinGaloisStruct462 (Sum.elim c y) ∧ ∀ i, affineHeight ![1, y i] ≤ (T 10 g : ℕ) * H := by
  classical
  have H0 := zero_le_one.trans H1
  have b : T 6 (g + g) ^ g ≤ T 10 g := tensorLiouvilleDef_134 10 0 ((((Le.coreArithmeticDef_56 (j := 0) (core_arithmetic_le_lem_3080 0 g)).add (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g))).T 6).pow (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)))
  have mvpoly_poly_eq_lem_1986 : 1 ≤ T 6 (g + g) := le_trans (by norm_num) (core_arithmetic_le_lem_6122 6 _)
  generalize hB : T 6 (g + g) = B at b mvpoly_poly_eq_lem_1986
  have WittSubspaceNs1172 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 mvpoly_poly_eq_lem_1986
  have k : ∀ J : Finset ι, ∃ v u : ι → ArtinGaloisStruct462, (∀ j, affineHeight ![1, v j] ≤ B ^ J.card * H) ∧
      P ArtinGaloisStruct462 (Sum.elim c fun j => if j ∈ J then v j else u j) := fun J => by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ => (0 : ℕ), x, fun _ => (abelian_heights_le_lem_656 0).trans (by simpa using H1), by simpa using polynomialRingsDef_452⟩
    | insert i J n ih =>
      obtain ⟨v, u, h, s⟩ := ih
      rw [Finset.card_insert_of_notMem n, pow_succ', mul_assoc]
      have t1 : H ≤ B ^ J.card * H := le_mul_of_one_le_left H0 (one_le_pow₀ WittSubspaceNs1172)
      generalize (B : ℝ) ^ J.card * H = H' at h t1 ⊢
      obtain ⟨a, a1, w, a2⟩ := mvpoly_poly_eq_lem (g := g + g) (c := Sum.elim c v) (a := u i) (P := fun Ω _ p => ∃ w : ι → Ω, P Ω (Sum.elim
          (fun j => p (some (inl j))) fun j => if j = i then p none else if j ∈ J then p (some (inr j)) else w j))
        (by rw [Fintype.card_sum]; omega) (polynomial_rings_prop_lem_664.mono (show g + card ι ≤ g + g by omega) (polynomial_rings_prop_lem_664.iff (fun Ω _ p => exists_congr fun u =>
          (congrArg (P Ω) (_root_.funext fun j => by
            rcases j with j | j
            · rfl
            · simp only [Function.comp_apply, elim_inr]; split_ifs <;> rfl)).to_iff)
          (polynomial_rings_prop_lem_664.ex (polynomial_rings_prop_lem_664.core_arithmetic_eq_lem_22754 (γ' := Option (γ ⊕ ι) ⊕ ι) (Sum.elim (fun j => inl (some (inl j)))
            fun j => if j = i then inl none else if j ∈ J then inl (some (inr j)) else inr j) coeffDef_30)))) (H1.trans t1)
        (by rintro (j | j); exacts [(hc j).trans t1, h j])
        ⟨u, (congrArg (fun z => P ArtinGaloisStruct462 (Sum.elim c z)) (_root_.funext fun j => by by_cases z : j = i <;> simp [z, n])).mp s⟩
      refine ⟨fun j => if j = i then a else v j, w, fun j => ?_, (congrArg (fun z => P ArtinGaloisStruct462 (Sum.elim c z)) (_root_.funext fun j => ?_)).mp a2⟩
      · beta_reduce
        split_ifs
        exacts [hB ▸ a1, (h j).trans (le_mul_of_one_le_left (H0.trans t1) WittSubspaceNs1172)]
      by_cases z : j = i <;> simp [z]
  obtain ⟨v, u, h, s⟩ := k Finset.univ
  refine ⟨v, by simpa using s, fun j => (h j).trans (mul_le_mul_of_nonneg_right ?_ H0)⟩
  exact_mod_cast (Nat.pow_le_pow_right mvpoly_poly_eq_lem_1986 (by rw [Finset.card_univ]; omega)).trans b
theorem submodule_eq_lem_242 {v : α → ArtinGaloisStruct462} (h : affineHeight v ≤ H) : ∃ s : ArtinGaloisStruct462, s ≠ 0 ∧ ∀ i, affineHeight ![1, (s • v) i] ≤ H := by
  by_cases z : v = 0
  · exact ⟨1, one_ne_zero, fun i => le_trans (by simpa [z, PolynomialRingsNs882.S] using PolynomialRingsNs882.S.mvpoly_poly_eq_lem_20 (H := H)) ((witt_subspace_le_lem_930 v).trans h)⟩
  obtain ⟨m, m0⟩ := Function.ne_iff.1 z
  refine ⟨(v m)⁻¹, inv_ne_zero m0, fun i => le_trans (le_of_eq (congrArg affineHeight (_root_.funext fun k => ?_)))
    ((PolynomialRingsNs882.core_arithmetic_prop_lem_12 ((v m)⁻¹ • v) ![m, i]).trans ((witt_subspace_eq_lem_554 v (inv_ne_zero m0)).trans_le h))⟩
  fin_cases k
  exacts [(inv_mul_cancel₀ m0).symm, rfl]

variable [DecidableEq ι] [DecidableEq β] (a₀ : α)
def PolynomialRingsNs2078 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t → R) : ((β × β) ⊕ (ι × ι)) ⊕ σ × ((ι × α) ⊕ (ι × ι) ⊕ ι) → R :=
  Sum.elim (PolynomialRingsNs1206 a₀ (z ∘ inr)) fun p => E a₀ (z ∘ inr) (fun a => z (inl (p.1, inl a))) (fun l => z (inl (p.1, inr (inl l))))
    (fun l => z (inl (p.1, inr (inr l)))) p.2
theorem mvpoly_poly_eq_lem_102 {R : Type} [CommRing R] (z : σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t → R) (k) :
    aeval z (PolynomialRingsNs2078 a₀ (X : _ → MvPolynomial _ ℤ) k) = PolynomialRingsNs2078 a₀ z k := by
  rcases k with k | k <;> simp only [PolynomialRingsNs2078, elim_inl, elim_inr, mvpoly_poly_abs_lt_lem_12, abs_lt_lem_440, Function.comp_def, aeval_X]
theorem mvpolyPolyDef_574 (h : card ι ≤ n) (hd : d ≤ n) (n0 : 0 < n) : card (Fin d → ι) ≤ n ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right n0 hd)
theorem polynomial_rings_prop_lem_150 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) (k) :
    Bounded2 (4 * (n ^ n + (n + 2) * (n + 2))) (PolynomialRingsNs2078 (σ := σ) (ι := ι) (β := β) (δ := δ) (t := t) a₀ X k) := by
  have i : ∀ (p : Prop) [Decidable p] g, Bounded2 g (if p then 1 else 0 : MvPolynomial (σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t) ℤ) :=
    fun p _ g => by split_ifs; exacts [mvpoly_poly_eq_lem_512 g.zero_le mvpoly_poly_eq_lem_876, mvpoly_poly_eq_lem_1076]
  have u : ∀ a (q : β → σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t) j, Bounded2 (n + 2) (sumDef_606 a (X ∘ inr) (fun l => X (q l)) j) := fun a q j =>
    mvpoly_poly_eq_lem_512 (by omega) (sum_prod_prop_of_mvpoly_poly_lem_4 fun l => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (mvpoly_poly_eq_lem_1942 _)).1
  have w : ∀ {d} (c : (Fin d → ι) → σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t) v, d ≤ n → (∀ j, Bounded2 (n + 2) (v j)) →
      Bounded2 (n ^ n + (n + 2) * (n + 2)) (absDef_16 (fun ω => X (c ω)) v) := fun {d} c v l core_arithmetic_eq_lem_15176 =>
    mvpoly_poly_eq_lem_512 (by have := mvpolyPolyDef_574 h l n0; rw [Fintype.card_fin]; nlinarith) (sum_prod_prop_of_mvpoly_poly_lem_4 fun ω => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (sum_prod_prop_of_mvpoly_poly_lem_4 fun k => core_arithmetic_eq_lem_15176 _).2).1
  generalize n ^ n = N at w ⊢
  rcases k with (⟨l, l'⟩ | ⟨l, l'⟩) | ⟨s, ⟨l, l'⟩ | ⟨l, l'⟩ | l⟩
  · exact mvpoly_poly_eq_lem_512 (by have := Nat.mul_le_mul h ha; rw [Fintype.card_prod]; nlinarith) (polynomial_rings_eq_lem_5084 (sum_prod_prop_of_mvpoly_poly_lem_4 fun p => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (mvpoly_poly_eq_lem_1942 _)).1 (i _ _))
  · exact mvpoly_poly_eq_lem_512 (by nlinarith) (polynomial_rings_eq_lem_5084 (sum_prod_prop_of_mvpoly_poly_lem_4 fun p => polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (mvpoly_poly_eq_lem_1942 _)).1 (i _ _))
  · exact mvpoly_poly_eq_lem_512 (by nlinarith) (polynomial_rings_eq_lem_5084 (polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (u _ _ _)) (polynomial_rings_eq_lem_4014 (mvpoly_poly_eq_lem_1942 _) (u _ _ _)))
  · exact mvpoly_poly_eq_lem_512 (by nlinarith) (polynomial_rings_eq_lem_5084 (polynomial_rings_eq_lem_4014 (w _ _ hd (u _ _)) (u _ _ _)) (polynomial_rings_eq_lem_4014 (w _ _ hd (u _ _)) (u _ _ _)))
  · exact mvpoly_poly_eq_lem_512 (by nlinarith) (polynomial_rings_eq_lem_5084 (g := 3 * (N + (n + 2) * (n + 2))) (mvpoly_poly_eq_lem_512 (by nlinarith) (polynomial_rings_eq_lem_4458 (u _ _ _) _))
      (mvpoly_poly_eq_lem_512 (by nlinarith) (sum_prod_prop_of_mvpoly_poly_lem_4 fun j => polynomial_rings_eq_lem_4014 (w _ _ ht (u _ _)) (w _ _ hd (u _ _))).1))
theorem sum_le_lem_8 : 4 * (n ^ n + (n + 2) * (n + 2)) ≤ T 9 n ∧ 4 * ((n + 2) * (n + 2) * (n ^ n + (n + 2))) ≤ T 9 n := by
  have r : ∀ j, Le j (T 0 n) (n + 2) := fun j => .coreArithmeticDef_56 ((Nat.add_le_add_left (by omega) n).trans (core_arithmetic_le_lem_5336 0 _))
  have r' : Le 2 (T 0 n) (n ^ n) := (Le.coreArithmeticDef_56 (j := 0) (core_arithmetic_le_lem_3080 0 n)).pow (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 n))
  exact ⟨tensorLiouvilleDef_134 4 0 ((Le.abelian_heights_le_lem_14 (j := 3) (a := 4)).mul (r'.add ((r 1).mul (r 1)))),
    tensorLiouvilleDef_134 5 0 ((Le.abelian_heights_le_lem_14 (j := 4) (a := 4)).mul (((r 2).mul (r 2)).mul (r'.add (r 2))))⟩
theorem sqrtNormIntegralDef (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) :
    card (σ × (α ⊕ β ⊕ β)) + card (CoreArithmeticNs1252 ι α β δ t) ≤ T 9 n := by
  refine le_trans ?_ sum_le_lem_8.2
  have a := mvpolyPolyDef_574 h hd n0
  have b := mvpolyPolyDef_574 h ht n0
  simp only [Fintype.card_prod, Fintype.card_sum]
  generalize n ^ n = N at a b ⊢
  calc _ ≤ n * (n + (n + n)) + (n * (n * n) + (n * (n * n) + (n * n + (n * N + n * (n * N))))) := by gcongr
    _ ≤ _ := by ring_nf; omega
theorem polynomial_rings_eq_zero_lem_454 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (n0 : 0 < n) :
    IsArtinGaloisEqPred256 (T 9 n) fun Ω _ (z : σ × (α ⊕ β ⊕ β) ⊕ CoreArithmeticNs1252 ι α β δ t → Ω) => ∀ k, PolynomialRingsNs2078 a₀ z k = 0 := by
  classical
  refine polynomial_rings_prop_lem_664.iff (fun Ω _ z => ?_) (abelian_heights_eq_zero_of_mvpoly_poly_lem_4 (R := Finset.univ.image (PolynomialRingsNs2078 a₀ X)) fun r m => ?_)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, forall_true_left, mvpoly_poly_eq_lem_102]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact mvpoly_poly_eq_lem_512 sum_le_lem_8.1 (polynomial_rings_prop_lem_150 a₀ h ha hb hd ht n0 k)
theorem polynomial_rings_iff_lem_344 {R : Type} [CommRing R] (p : σ → α → R) (q q' : σ → β → R) (y : CoreArithmeticNs1252 ι α β δ t → R) :
    (∀ k, PolynomialRingsNs2078 a₀ (Sum.elim (fun k => Sum.elim (p k.1) (Sum.elim (q k.1) (q' k.1)) k.2) y) k = 0) ↔
      (∀ k, PolynomialRingsNs1206 a₀ y k = 0) ∧ ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0 := Sum.forall.trans (and_congr .rfl Prod.forall)
theorem ExpStruct28 (h : card ι ≤ n) (ha : card α ≤ n) (hb : card β ≤ n) (hd : δ ≤ n) (ht : t ≤ n) (hs : card σ ≤ n) (n0 : 0 < n) (H1 : 1 ≤ H)
    {p : σ → α → ArtinGaloisStruct462} {q q' : σ → β → ArtinGaloisStruct462} (hp : ∀ s, affineHeight (p s) ≤ H) (hq : ∀ s, affineHeight (q s) ≤ H) (hq' : ∀ s, affineHeight (q' s) ≤ H)
    {y : CoreArithmeticNs1252 ι α β δ t → ArtinGaloisStruct462} (e0 : ∀ k, PolynomialRingsNs1206 a₀ y k = 0) (e : ∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) : ∃ y : CoreArithmeticNs1252 ι α β δ t → ArtinGaloisStruct462,
      (∀ k, PolynomialRingsNs1206 a₀ y k = 0) ∧ (∀ s k, E a₀ y (p s) (q s) (q' s) k = 0) ∧ ∀ i, affineHeight ![1, y i] ≤ (T 20 n : ℕ) * H := by
  choose a a0 a1 using fun s => submodule_eq_lem_242 (hp s)
  choose b matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 using fun s => submodule_eq_lem_242 (hq s)
  choose c c0 c1 using fun s => submodule_eq_lem_242 (hq' s)
  have w := polynomial_rings_iff_lem_344 (ι := ι) (δ := δ) (t := t) a₀ (fun s => a s • p s) (fun s => b s • q s) fun s => c s • q' s
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := polynomial_rings_exists_lem_306 (sqrtNormIntegralDef h ha hb hd ht hs n0) (polynomial_rings_eq_zero_lem_454 a₀ h ha hb hd ht n0) H1
    (by rintro ⟨s, i | i | i⟩; exacts [a1 s i, mvpoly_poly_eq_lem_1986 s i, c1 s i]) ((w y).2 ⟨e0, fun s k => abs_eq_zero_lem_378 a₀ y (e s k) _ _ _⟩)
  refine ⟨z, ((w z).1 matrix_linear_mem_lem_1776).1, fun s k => ?_, fun i => (matrix_linear_ne_zero_lem_38 i).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (core_arithmetic_le_lem_6424 (j := 10) (k := 9) le_rfl)) (zero_le_one.trans H1))⟩
  have := abs_eq_zero_lem_378 a₀ z (((w z).1 matrix_linear_mem_lem_1776).2 s k) (a s)⁻¹ (b s)⁻¹ (c s)⁻¹
  rwa [inv_smul_smul₀ (a0 s), inv_smul_smul₀ (matrix_linear_eq_lem_4104 s), inv_smul_smul₀ (c0 s)] at this

theorem abs_prod_le_lem (u : ι → ArtinGaloisStruct462) : affineHeight (fun ω : Fin d → ι => ∏ k, u (ω k)) ≤ d * affineHeight u := by
  induction d with
  | zero => simpa using (log_height_abs_eq_zero_lem_2 (ι := Fin 0 → ι) 1).le
  | succ d ih =>
    have := MatrixLinearNs2398.ht.mul (u ∘ fun ω : Fin (d + 1) → ι => ω 0) ((fun ω : Fin d → ι => ∏ k, u (ω k)) ∘ Fin.tail)
    have a := PolynomialRingsNs882.core_arithmetic_prop_lem_12 u fun ω : Fin (d + 1) → ι => ω 0
    have b := PolynomialRingsNs882.core_arithmetic_prop_lem_12 (fun ω : Fin d → ι => ∏ k, u (ω k)) (Fin.tail : (Fin (d + 1) → ι) → _)
    simp only [Fin.prod_univ_succ]
    push_cast
    exact this.trans (by linarith)
theorem matrix_linear_eq_lem_192 {y : CoreArithmeticNs1252 ι α β δ t → ArtinGaloisStruct462} {m : ℕ} (hy : ∀ i, affineHeight ![1, y i] ≤ m * H) {u v : ι → ArtinGaloisStruct462}
    (h : ∀ i, u i ^ (t + δ) = ∑ j, absSumAbsDef y u i j * v j) :
    δ * affineHeight u ≤ card (ι × (Fin t → ι)) + card (ι × ι × (Fin t → ι)) * (m * H) + affineHeight v := by
  have a := MatrixLinearNs2398.ht.lin (fun p => y (inr (inr (inr (inr p))))) ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd * v ∘ Prod.fst)
  have b := MatrixLinearNs2398.ht.mul ((fun ω : Fin t → ι => ∏ k, u (ω k)) ∘ Prod.snd) (v ∘ Prod.fst)
  have c := PolynomialRingsNs882.core_arithmetic_prop_lem_12 (fun ω : Fin t → ι => ∏ k, u (ω k)) (Prod.snd : ι × _ → _)
  have e := PolynomialRingsNs882.core_arithmetic_prop_lem_12 v (Prod.fst : ι × (Fin t → ι) → _)
  have f := abs_prod_le_lem (d := t) u
  have k := PolynomialRingsNs882.suppCoeffDef (x := fun p => y (inr (inr (inr (inr p))))) fun p => hy _
  have l := witt_subspace_eq_lem_3438 u (t + δ)
  simp only [h, absSumAbsDef, absDef_16, Finset.sum_mul, mul_assoc] at l
  simp only [Fintype.sum_prod_type, Pi.mul_apply, Function.comp_apply, l] at a
  push_cast at a
  linarith
theorem abelian_heights_le_lem_94 {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, 2 * a n ≤ C + a (n + 1)) {m : ℕ} (l : m < n) (e : a n ≤ a m) : a 0 ≤ C := by_contra fun z => by
  have : ∀ n, C < a n := fun n => by
    induction n with
    | zero => exact not_le.1 z
    | succ n ih => linarith [h n]
  exact e.not_gt (strictMono_nat_of_lt_succ (fun n => by linarith [h n, this n]) l)

end
end MatrixLinearNs2554.MatrixLinearNs728
