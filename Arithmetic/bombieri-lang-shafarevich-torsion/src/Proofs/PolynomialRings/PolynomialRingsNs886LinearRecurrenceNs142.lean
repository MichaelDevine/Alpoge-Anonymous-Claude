import Proofs.PolynomialRings.PolynomialRingsNs532MatrixLinearNs1980
import Proofs.PolynomialRings.PolynomialRingsNs1302PolynomialRingsEq
import Proofs.ConvexMeasure.ConvexMeasureNs1028CoreArithmeticNs1934

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2040.PolynomialRingsNs886
open MvPolynomial Filter DynamicalSetting PolynomialRingsNs2250.A PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918
open ConvexMeasureNs208.ConvexMeasureNs1028 (CoreArithmeticNs1934 PolynomialRingsNs988 AbelianHeightsNs314)
open PolynomialRingsNs1080 (LinearRecurrenceNs138 PolynomialRingsStruct272 IdealPrimeStruct74)
section
variable {ι κ α : Type}
def LinearRecurrenceNs142 (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : CoreArithmeticNs226 κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, LinearRecurrenceNs138 n T S ∧ (∃ y, y ∈ S) ∧ PolynomialRingsNs1080.IsMvpolyPolyEqZeroPred22 n (insert x S)

theorem snd (ideal_eq_lem_406 : PolynomialRingsStruct272) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, LinearRecurrenceNs142 n T x) : AbelianHeightsNs314 c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (ideal_eq_lem_406 _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem IdealPrimeStruct50 (P : Ideal (CoreArithmeticNs226 ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), ArtinGaloisNs3042.polyIdealPrimeDef ℂ y = P := by
  let f : CoreArithmeticNs226 ι →ₐ[ℂ] FractionRing (CoreArithmeticNs226 ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [ArtinGaloisNs3042.polyIdealPrimeDef, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := CoreArithmeticNs226 ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def IsTendstoNeZeroPred2 : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), Closed2 U Z → ∀ᶠ b in atTop, LinearRecurrenceNs138 b U Z
theorem tendsto_eq_lem_400 (dom : MatrixLinearNs1186) (polynomial_rings_eq_lem_818 : IdealPrimeStruct74) (cs : IsTendstoNeZeroPred2) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → CoreArithmeticNs226 ι) (w : CoreArithmeticNs226 ι) (x : κ → ℂ) : ∀ᶠ n in atTop, LinearRecurrenceNs142 n ((· ∘ π) '' PolynomialRingsNs988 q w) x := by
  by_cases h : x ∈ CoreArithmeticNs1934 ((· ∘ π) '' PolynomialRingsNs988 q w)
  swap
  · simp only [CoreArithmeticNs1934, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (CoreArithmeticNs226 ι) := ⟨⟨{F | ∃ f : CoreArithmeticNs226 κ, eval x f ≠ 0 ∧ ∀ y ∈ PolynomialRingsNs988 q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, sum_eq_lem_1946⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (PolynomialRingsNs988 q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace sum_eq_lem_1946 := Set.disjoint_left.1 sum_eq_lem_1946
  obtain ⟨Ω, _, _, y, rfl⟩ := IdealPrimeStruct50 P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : CoreArithmeticNs226 ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : CoreArithmeticNs226 ι) / aeval y (1 : CoreArithmeticNs226 ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : PolynomialRingsNs988 q w ∈ gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => sum_eq_lem_1946 m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' PolynomialRingsNs988 q w | ∀ A ∈ (ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y ∘ π) : Set (CoreArithmeticNs226 κ)), eval u A = 0} ∈ gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (polynomial_rings_eq_lem_818 κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine sum_eq_lem_1946 (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem zmodZmodDef {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → CoreArithmeticNs226 ι) (w : CoreArithmeticNs226 ι)
    (b : AbelianHeightsNs314 c ((· ∘ (f ∘ π ∘ e)) '' PolynomialRingsNs988 (fun a => rename f (q a)) (rename f w))) : AbelianHeightsNs314 c ((· ∘ π) '' PolynomialRingsNs988 q w) := by
  have m : ∀ z, z ∈ PolynomialRingsNs988 (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ PolynomialRingsNs988 q w := fun z => by simp only [PolynomialRingsNs988, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev ArtinGaloisJoinNs (n : ℕ) := Fin n → Option (Fin n)
abbrev MatrixLinearNs1768 (n : ℕ) := ArtinGaloisJoinNs n × ArtinGaloisJoinNs n ⊕ ArtinGaloisJoinNs n ⊕ Fin n
def polynomialRingsDef_896 {n : ℕ} (v : MatrixLinearNs1768 n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' PolynomialRingsNs988 (fun w => mvpolyPolySumDef_2 fun w' => v (.inl (w, w'))) (mvpolyPolySumDef_2 ((v ∘ .inr) ∘ .inl))
def ConvexMeasureNs1758 {n : ℕ} (b : ℕ) (v : MatrixLinearNs1768 n → ℂ) : Prop := ∀ π, LinearRecurrenceNs142 b (polynomialRingsDef_896 v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : ArtinGaloisNs206) (E : PolynomialRingsNs1080.PolynomialRingsNs96.IsPolynomialRingsExistsPred184) {Γ : CoreArithmeticNs2664} {N n : Γ.α → ℕ}
include K
theorem artinGaloisDef_540 (hN : PolynomialRingsNs1072 Γ N) {v : ∀ a, MatrixLinearNs1768 (N a) → ℂ} (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : PolynomialRingsNs280 Γ π) : AbelianHeightsNs16 Γ fun a => polynomialRingsDef_896 (v a) (π a) := by
  have t := artinGaloisDef_1050 K hN
  have convexMeasureDef_648 : SchemesCurvesNs588 Γ fun a => ArtinGaloisJoinNs (N a) := ((K.core_arithmetic_eq_lem_18274 Γ _ (fun _ => Unit) N).2.2.1 ((K.core_arithmetic_eq_lem_18274 Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := IsMvpolyPolyLtPred22 K Γ fun a => Fin (N a)
  have abelianHeightsDef_260 := polynomial_rings_eq_lem_68 K (Γ.polynomialRingsDef_562 fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.core_arithmetic_eq_lem_18274 ((Γ.polynomialRingsDef_562 fun a => Fin (N a)).primeDef_258 fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (coeffDef_22 K abelianHeightsDef_260 (coeffDef_22 K w hπ :) :)
    (polynomial_rings_eq_lem_96 K (Γ.polynomialRingsDef_562 fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : IsPolynomialRingsEqPred490 (Γ.polynomialRingsDef_562 fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (polynomial_rings_eq_lem_1446 K abelianHeightsDef_260 (artin_galois_eq_zero_lem K Γ fun a => Fin (N a)) d :)
  have u := polynomial_rings_eq_lem_68 K Γ fun a => ArtinGaloisJoinNs (N a)
  have u1 := polynomial_rings_eq_lem_68 K (Γ.primeDef_258 fun a => ArtinGaloisJoinNs (N a)) fun z => ArtinGaloisJoinNs (N z.1)
  have c : IsPolynomialRingsEqPred490 (Γ.primeDef_258 fun a => ArtinGaloisJoinNs (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (polynomial_rings_eq_lem_1446 K u1 (polynomial_rings_eq_lem_934 K u (PolynomialRingsNs1080.PolynomialRingsNs532.polynomial_rings_eq_lem_1228 K core_arithmetic_eq_lem_15176 :) :) (coeffDef_30 K (coeffDef_22 K u1 (polynomial_rings_eq_lem_96 K Γ fun a => ArtinGaloisJoinNs (N a)) :) (polynomial_rings_eq_lem_96 K (Γ.primeDef_258 fun a => ArtinGaloisJoinNs (N a)) fun z => ArtinGaloisJoinNs (N z.1)) :) :)
  have q : PolynomialRingsNs1080.PolynomialRingsNs532.MatrixLinearNs1980 Γ fun a w => mvpolyPolySumDef_2 fun w' => v a (.inl (w, w')) := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 _ _ (polynomial_rings_eq_lem_6492 K u t :)).1 _ (coeffDef_22 K u hN :)).2.1 _ c
  have r := ((K.matrix_linear_eq_of_mvpoly_poly_lem_274 _ _ t).1 _ hN).2.1 _ (PolynomialRingsNs1080.PolynomialRingsNs532.polynomial_rings_eq_lem_1228 K (PolynomialRingsNs1080.PolynomialRingsNs532.combinatoricsGraphDef_34 K core_arithmetic_eq_lem_15176 :) :)
  have s : AbelianHeightsNs16 Γ fun a => PolynomialRingsNs988 (fun w => mvpolyPolySumDef_2 fun w' => v a (.inl (w, w'))) (mvpolyPolySumDef_2 ((v a ∘ .inr) ∘ .inl)) :=
    (matrix_linear_eq_lem_6810 K (polynomial_rings_eq_lem_2910 K (polynomial_rings_eq_lem_6492 K w convexMeasureDef_648 :) (eq K (PolynomialRingsNs1080.PolynomialRingsNs532.wittWittMvpolyDef_10 K t q :) (absDef_12 K _))) (matrix_linear_not_lem K (eq K r.2 (absDef_12 K _))) :)
  exact PolynomialRingsNs1080.PolynomialRingsNs1302.polynomial_rings_eq_lem_4404 K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem polynomial_rings_eq_lem_3538 {κ : Γ.α → Type} [∀ a, InjTypeclass (κ a)] [∀ a, Fintype (κ a)] (t : SchemesCurvesNs588 Γ κ) (hn : PolynomialRingsNs1072 Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : AbelianHeightsNs16 Γ T) {x : ∀ a, κ a → ℂ} (hx : IsPolynomialRingsEqPred490 Γ x) :
    PolynomialRingsNs1076 Γ fun a => LinearRecurrenceNs142 (n a) (T a) (x a) := by
  refine polynomial_rings_iff_lem_110 K (PolynomialRingsNs1080.PolynomialRingsNs532.tot_deg_le_lem_164 K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ PolynomialRingsNs1080.IsMvpolyPolyEqZeroPred22 (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := polynomial_rings_eq_lem_6492 K m t
    exact (matrix_linear_eq_lem_6810 K (polynomial_rings_exists_lem_538 K t' (IsSubmoduleAbsExistsPred2 K (pS K m hT :) (eq K hA.2 (absDef_12 K _)))) (matrix_linear_not_lem K (eq K (poly_eq_of_mvpoly_lem_20 K t' hA (polynomial_rings_eq_lem_934 K m hx :) :) (absDef_12 K _))) :)
  · have t' := polynomial_rings_eq_lem_6492 K m t
    have w := IsMvpolyPolyLtPred22 K Δ fun b => κ (σ b)
    have s : AbelianHeightsNs16 Δ fun b => insert (x (σ b)) (S b) := (polynomial_rings_iff_lem_110 K (val_iff_lem_150 K (polynomial_rings_eq_lem_6492 K w t' :) (artin_galois_eq_zero_lem K Δ fun b => κ (σ b)) (polynomial_rings_eq_lem_934 K w (polynomial_rings_eq_lem_934 K m hx :) :) :) hS :)
    exact (matrix_linear_eq_lem_6810 K (norm_exists_lem_136 K t' hS) (PolynomialRingsNs1080.PolynomialRingsNs532.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 K t' E (coeffDef_22 K m hn :) s) :)
theorem polynomial_rings_eq_lem_1896 (hN : PolynomialRingsNs1072 Γ N) (hn : PolynomialRingsNs1072 Γ n) {v : ∀ a, MatrixLinearNs1768 (N a) → ℂ} (core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 Γ v) : PolynomialRingsNs1076 Γ fun a => ConvexMeasureNs1758 (n a) (v a) := by
  have t := artinGaloisDef_1050 K hN
  have u := polynomial_rings_eq_lem_68 K Γ fun a => Fin (N a) → Fin (N a)
  have v' := polynomial_rings_eq_lem_934 K u core_arithmetic_eq_lem_15176
  exact (polynomial_rings_eq_lem_2910 K (((K.core_arithmetic_eq_lem_18274 Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (polynomial_rings_eq_lem_3538 K E (polynomial_rings_eq_lem_6492 K u t :) (coeffDef_22 K u hn :) (artinGaloisDef_540 K (coeffDef_22 K u hN :) v' (polynomial_rings_eq_lem_96 K Γ fun a => Fin (N a) → Fin (N a)) :)
    (PolynomialRingsNs1080.PolynomialRingsNs532.combinatoricsGraphDef_34 K (PolynomialRingsNs1080.PolynomialRingsNs532.combinatoricsGraphDef_34 K v' :) :) :) :)

theorem computable_tot_deg_le_lem (L : PolynomialRingsStruct2) (dom : MatrixLinearNs1186) (ideal_eq_lem_406 : PolynomialRingsStruct272) (polynomial_rings_eq_lem_818 : IdealPrimeStruct74) (cs : IsTendstoNeZeroPred2) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → CoreArithmeticNs226 (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → AbelianHeightsNs314 c ((· ∘ π) '' PolynomialRingsNs988 q w) := by
  have hN : PolynomialRingsNs1072 (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have core_arithmetic_eq_lem_15176 : IsPolynomialRingsEqPred490 (top L) fun a (i : MatrixLinearNs1768 a.1) => a.2 (InjTypeclass.cd i) := K.core_arithmetic_eq_lem_20320.2.2.1 ((top L).primeDef_258 fun a => MatrixLinearNs1768 a.1) (fun z => InjTypeclass.cd z.2) (polynomial_rings_eq_lem_96 K (top L) fun a => MatrixLinearNs1768 a.1)
  have u := polynomial_rings_eq_lem_68 K (top L) fun _ => ℕ
  have f : PolynomialRingsNs1076 ((top L).primeDef_258 fun _ => ℕ) fun z => ConvexMeasureNs1758 z.2 (z.1.2 ∘ (InjTypeclass.cd : MatrixLinearNs1768 z.1.1 → ℕ)) := (polynomial_rings_eq_lem_1896 K E (coeffDef_22 K u hN :) (polynomial_rings_eq_lem_96 K (top L) fun _ => ℕ) (polynomial_rings_eq_lem_934 K u core_arithmetic_eq_lem_15176 :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), ConvexMeasureNs1758 b (t ∘ (InjTypeclass.cd : MatrixLinearNs1768 k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have IsNormLePred22 : ∀ (k : ℕ) (v : MatrixLinearNs1768 k → ℂ), ∃ b, ConvexMeasureNs1758 b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (tendsto_eq_lem_400 dom polynomial_rings_eq_lem_818 cs π _ _ _ : ∀ᶠ b in atTop, LinearRecurrenceNs142 b (polynomialRingsDef_896 v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (IsNormLePred22 k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd ideal_eq_lem_406 fun x => ?_⟩
  have p := (K.matrix_linear_eq_of_mvpoly_poly_lem_274 (top L) (fun a => Fin a.1) (artinGaloisDef_1050 K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : ArtinGaloisJoinNs n → ℂ, w = mvpolyPolySumDef_2 c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : ArtinGaloisJoinNs n × ArtinGaloisJoinNs n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (mvpolyPolySumDef_2 fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (InjTypeclass.cd : MatrixLinearNs1768 n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp InjTypeclass.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : PolynomialRingsNs988 q (mvpolyPolySumDef_2 c') = PolynomialRingsNs988 (fun w => mvpolyPolySumDef_2 fun w' => d (w, w')) (mvpolyPolySumDef_2 c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : PolynomialRingsStruct2) (dom : MatrixLinearNs1186) (ideal_eq_lem_406 : PolynomialRingsStruct272) (polynomial_rings_eq_lem_818 : IdealPrimeStruct74) (cs : IsTendstoNeZeroPred2) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → CoreArithmeticNs226 ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → AbelianHeightsNs314 c ((· ∘ π) '' PolynomialRingsNs988 q w) := by
  refine (computable_tot_deg_le_lem K E L dom ideal_eq_lem_406 polynomial_rings_eq_lem_818 cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact zmodZmodDef f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end PolynomialRingsNs2040.PolynomialRingsNs886
