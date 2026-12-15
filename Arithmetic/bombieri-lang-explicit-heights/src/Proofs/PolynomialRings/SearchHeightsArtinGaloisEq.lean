import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

namespace PolynomialRingsNs416

lemma artin_galois_eq_lem_8756 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [SearchProcedure.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma polynomial_rings_lt_lem_208 {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    IsCoreArithmeticExistsPred22 (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [IsCoreArithmeticExistsPred22, List.getD_eq_getElem?_getD, h]

lemma coeff_iff_lem_86 {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    IsCoreArithmeticExistsPred22 T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [IsCoreArithmeticExistsPred22, List.getD_eq_getElem?_getD, h]

def witt_subspace_eq_of_mvpoly_poly_lem (N : ℕ) (U : SearchProcedure) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : SearchProcedure) (η : ℕ → ℂ) : ℂ := U.val (IsCoreArithmeticExistsPred22 (List.range N) η)

lemma sum_eq_lem_2234 {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : SearchProcedure) :
    aeval w (witt_subspace_eq_of_mvpoly_poly_lem n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := artin_galois_eq_lem_8756 (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma mvpoly_poly_eq_lem_2244 (n : ℕ) (U : SearchProcedure) :
    rename Fin.val (witt_subspace_eq_of_mvpoly_poly_lem n U) = U.val (IsCoreArithmeticExistsPred22 (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := artin_galois_eq_lem_8756 (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, polynomial_rings_lt_lem_208]

lemma mvpoly_poly_eq_lem_994 (N : ℕ) (U : SearchProcedure) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (witt_subspace_eq_of_mvpoly_poly_lem N U) := by
  rw [sum_eq_lem_2234]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, polynomial_rings_lt_lem_208]

lemma polynomial_rings_eq_zero_lem_290 {N : ℕ} {η x : ℕ → ℂ} (h : Below N η x) (U : SearchProcedure) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [mvpoly_poly_eq_lem_994] at hU ⊢; exact h _ hU

lemma artin_galois_prop_lem_2382 {N : ℕ} {a b c : ℕ → ℂ} (h₁ : Below N a b) (h₂ : Below N b c) : Below N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma witt_subspace_eq_of_mvpoly_poly_lem_66 (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma polynomial_rings_eq_lem_2416 {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : Below N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← witt_subspace_eq_of_mvpoly_poly_lem_66] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma polynomial_rings_eq_lem_7378 {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    IsCoreArithmeticExistsPred22 T η = IsCoreArithmeticExistsPred22 T η' := by
  funext l; unfold IsCoreArithmeticExistsPred22; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma schemes_curves_prop_of_ideal_scheme_lem_508 (c : ArtinGaloisNs2698) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) : c.CoreArithmeticModelNs N T η' := by
  have h1 := polynomial_rings_eq_lem_7378 hT h
  have h2 := polynomial_rings_eq_lem_7378 (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.artinGaloisDef_50 N T η = c.artinGaloisDef_50 N T η' := by funext j; unfold ArtinGaloisNs2698.artinGaloisDef_50; rw [h1, h2]
  have hs : c.MatrixLinearNs108 N T η = c.MatrixLinearNs108 N T η' := by funext l j; unfold ArtinGaloisNs2698.MatrixLinearNs108; rw [hc, h1]
  have hf : c.sum_eq_lem_32 N T η = c.sum_eq_lem_32 N T η' := by funext i; unfold ArtinGaloisNs2698.sum_eq_lem_32; rw [hc]
  have hm : c.mvpolyPolyMvpolyDef N T η = c.mvpolyPolyMvpolyDef N T η' := by funext b I; unfold ArtinGaloisNs2698.mvpolyPolyMvpolyDef; rw [hs, hc]
  unfold ArtinGaloisNs2698.CoreArithmeticModelNs at core_arithmetic_eq_lem_15176 ⊢
  rw [h1, hc, hf, hm] at core_arithmetic_eq_lem_15176
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := core_arithmetic_eq_lem_15176
  exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128, fun i hi => by rw [← h i hi]; exact polynomial_rings_le_lem_1056 i hi, polynomial_rings_exists_lem_148, a7⟩

lemma polynomial_rings_prop_lem_1538 (hD : ComputableStruct8) (hV : IsPolynomialRingsEqPred1444) (c : ArtinGaloisNs2698) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) :
    c.CoreArithmeticModelNs N T x :=
  schemes_curves_prop_of_ideal_scheme_lem_508 c hT h (hD.map hV.1.1 ((N, T), c) η σ core_arithmetic_eq_lem_15176)

lemma polynomial_rings_prop_of_mvpoly_poly_lem_140 (hC : MvpolyPolyStruct146) (hB : CombinatoricsGraphNs518) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : SearchProcedure)
    (hs : size D ≤ s) (h0 : D.val (IsCoreArithmeticExistsPred22 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (IsCoreArithmeticExistsPred22 T x) = 0) : PolynomialRingsNs958 s T x := by
  refine ⟨witt_subspace_eq_of_mvpoly_poly_lem T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← mvpoly_poly_eq_lem_2244, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [sum_eq_lem_2234]
    refine (congrArg (fun y => SearchProcedure.val y D) (funext fun j => ?_)).trans hz
    rw [coeff_iff_lem_86]

lemma polynomial_rings_exists_lem_298 {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end PolynomialRingsNs416

end Arithmetic2.SearchHeights
