import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace ArtinGaloisNs1310
open MvPolynomial V.SchemeSetting SearchHeights

def IsMatrixLinearLePred76 {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem artin_galois_eq_lem_7180 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y = IsMatrixLinearLePred76 x y := rfl

theorem artin_galois_eq_lem_8756 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SearchProcedure) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SearchProcedure.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem polynomial_rings_eq_lem_1426 {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (IsMatrixLinearLePred76 x y i)) = IsMatrixLinearLePred76 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold IsMatrixLinearLePred76; split_ifs <;> rfl

theorem combinatorics_graph_eq_lem_1748 {R : Type} [CommRing R] (c : SearchProcedure) (u v : ℕ → R) (h : ∀ m ∈ c, ∀ i ∈ m.2, u i = v i) :
    c.val u = c.val v := by
  unfold SearchProcedure.val
  congr 1
  apply List.map_congr_left
  intro m hm
  congr 2
  exact List.map_congr_left (h m hm)

def core_arithmetic_lt_lem_330 (E : List SearchProcedure) : ℕ := (E.flatMap fun c => c.flatMap fun m => m.2).sum + 1

theorem artin_galois_lt_lem_656 (E : List SearchProcedure) {c : SearchProcedure} (hc : c ∈ E) {m : Bool × List ℕ} (hm : m ∈ c) {i : ℕ}
    (hi : i ∈ m.2) : i < core_arithmetic_lt_lem_330 E := by
  have : i ∈ E.flatMap fun c => c.flatMap fun m => m.2 :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩
  exact Nat.lt_succ_of_le (List.le_sum_of_mem this)

theorem artin_galois_eq_lem_4594 {R : Type} [CommRing R] (E : List SearchProcedure) {c : SearchProcedure} (hc : c ∈ E) (x y y' : ℕ → R)
    (h : ∀ j < core_arithmetic_lt_lem_330 E, y j = y' j) : c.val (IsMatrixLinearLePred76 x y) = c.val (IsMatrixLinearLePred76 x y') := by
  refine combinatorics_graph_eq_lem_1748 c _ _ fun m hm i hi => ?_
  unfold IsMatrixLinearLePred76
  split_ifs
  · rfl
  · exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) (artin_galois_lt_lem_656 E hc hm hi))

theorem mvpoly_poly_eq_lem_1990 {R : Type} [CommRing R] (v : ℕ → R) (c : SearchProcedure) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← artin_galois_eq_lem_8756 (aeval (R := ℤ) v)]; simp only [aeval_X]

theorem core_arithmetic_exists_lem_770 (r : MvPolynomial ℕ ℚ) : ∃ n : ℕ, n ≠ 0 ∧ ∃ R : MvPolynomial ℕ ℤ,
    ∀ v : ℕ → ℂ, (n : ℂ) * aeval v r = aeval v R := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_nz, C a.num, fun v => ?_⟩
    have e : (a : ℂ) = a.num / a.den := Rat.cast_def a
    have hd : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    simp only [aeval_C, map_intCast, eq_intCast]
    rw [show algebraMap ℚ ℂ a = (a : ℂ) from rfl, e]
    field_simp
  | add p q hp hq =>
    obtain ⟨n₁, h₁, R₁, e₁⟩ := hp
    obtain ⟨n₂, h₂, R₂, e₂⟩ := hq
    refine ⟨n₁ * n₂, mul_ne_zero h₁ h₂, (n₂ : MvPolynomial ℕ ℤ) * R₁ + (n₁ : MvPolynomial ℕ ℤ) * R₂, fun v => ?_⟩
    simp only [map_add, map_mul, map_natCast, ← e₁ v, ← e₂ v]
    push_cast
    ring
  | mul_X p i hp =>
    obtain ⟨n, h, R, e⟩ := hp
    exact ⟨n, h, R * X i, fun v => by simp only [map_mul, aeval_X, ← e v]; ring⟩

theorem mvpoly_poly_exists_lem_126 (x : ℕ → ℂ) (z : ℂ) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ P Q : MvPolynomial ℕ ℤ, aeval x Q ≠ 0 ∧ z * aeval x Q = aeval x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).mp hz
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨n, hn, R, coreArithmeticDef_1016⟩ := core_arithmetic_exists_lem_770 r
  obtain ⟨m, hm, S, coreArithmeticDef_1410⟩ := core_arithmetic_exists_lem_770 s
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  refine ⟨(m : MvPolynomial ℕ ℤ) * R, (n : MvPolynomial ℕ ℤ) * S, ?_, ?_⟩
  · simp only [map_mul, map_natCast, ← coreArithmeticDef_1410]
    exact mul_ne_zero hn' (mul_ne_zero hm' hs)
  · simp only [map_mul, map_natCast, ← coreArithmeticDef_1016, ← coreArithmeticDef_1410]
    field_simp

theorem mvpoly_poly_eq_lem_2200 (x : ℕ → ℂ) (l : List ℂ) (hl : ∀ z ∈ l, z ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ D : MvPolynomial ℕ ℤ, aeval x D ≠ 0 ∧ ∀ z ∈ l, ∃ P : MvPolynomial ℕ ℤ, z * aeval x D = aeval x P := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨D, hD, hP⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨P, Q, hQ, e⟩ := mvpoly_poly_exists_lem_126 x z (hl z (by simp))
    refine ⟨Q * D, by simp [hQ, hD], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨P * D, by simp only [map_mul]; rw [← mul_assoc, e]⟩
    · obtain ⟨P', e'⟩ := hP w hw
      exact ⟨Q * P', by simp only [map_mul]; rw [mul_left_comm, e']⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_66 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : ι → R) (p : MvPolynomial ι ℤ) :
    f (aeval a p) = aeval (fun i => f (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

def mvpolyPolyMvpolyDef_10 (h : IsMvpolyPolyDerivIffPred) (f : MvPolynomial ℕ ℤ) : SearchProcedure := Classical.choose ((h [] []).2.2.2.2.2.2 f)

theorem artin_galois_eq_of_mvpoly_poly_lem_120 (h : IsMvpolyPolyDerivIffPred) (f : MvPolynomial ℕ ℤ) {R : Type} [CommRing R] (v : ℕ → R) :
    (mvpolyPolyMvpolyDef_10 h f).val v = aeval v f := by
  have hs : (mvpolyPolyMvpolyDef_10 h f).val (X : ℕ → MvPolynomial ℕ ℤ) = f := (Classical.choose_spec ((h [] []).2.2.2.2.2.2 f)).1
  rw [mvpoly_poly_eq_lem_1990, hs]

theorem sumDef_22 (n : ℕ) (f : ℕ → ℂ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem core_arithmetic_eq_lem_16074 (x y : ℕ → ℂ) (j : ℕ) : coreArithmeticDef_1216 x y (2 * j) = x j := by simp [coreArithmeticDef_1216]

theorem core_arithmetic_eq_zero_lem_388 (x y : ℕ → ℂ) (j : ℕ) : coreArithmeticDef_1216 x y (2 * j + 1) = y j := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  simp only [coreArithmeticDef_1216, h1, one_ne_zero, ite_false]
  congr 1
  omega

end ArtinGaloisNs1310
end Arithmetic2.EffectiveForm
