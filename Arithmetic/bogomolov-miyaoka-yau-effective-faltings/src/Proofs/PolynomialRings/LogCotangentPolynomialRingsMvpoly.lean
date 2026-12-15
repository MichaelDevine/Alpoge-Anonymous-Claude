module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CoreArithmeticNs2600
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem mvpoly_poly_inj_le_lem_8 {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem mvpoly_poly_eq_lem_34 {g : ℕ} {σ : Type} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1090 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := core_arithmetic_le_lem_262 hG n (G b)
    have := artin_galois_le_lem_1256 hG b
    omega

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (artin_galois_le_lem_1256 hG x).le) h b

private theorem abelian_heights_le_lem_1150 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := matrix_eq_zero_lem_168.2 b
  rw [Function.iterate_one] at h
  refine le_trans (combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 ?_ b) h
  have := core_arithmetic_le_lem_262 matrix_eq_zero_lem_168.1 99 b
  omega

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_50 {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.SchemesCurvesNs168 o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem artin_galois_prop_lem_3028 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, polynomial_rings_prop_of_mvpoly_poly_lem_1090 h hb, he⟩

def polynomialRingsDef_336 (hΦ : Φ.PolynomialRingsNs1340 g c U T) : ArtinGaloisNs758 where
  K := K
  τ := U ⊕ T
  y := polynomialRingsDef_1208 c U ξ T
  indep := hΦ.2.2.2.2.1

theorem polynomial_rings_prop_lem_688 (hΦ : Φ.PolynomialRingsNs1340 g c U T) (j : γ) :
    AlgOfSize g (polynomialRingsDef_1208 c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (polynomialRingsDef_1208 c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem polynomial_rings_prop_lem_174 {G : ℕ → ℕ} (hT : PolynomialRingsNs54 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : AlgOfSize (G g) (polynomialRingsDef_1208 c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : QuotOfSize g ξ (ξ l / ξ b) :=
    ⟨X l, X b, mvpoly_poly_inj_le_lem_8 l hg, mvpoly_poly_inj_le_lem_8 b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (polynomialRingsDef_336 hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (hT : PolynomialRingsNs54 G) (hG : CoreArithmeticNs3170 G) (hΦ : Φ.PolynomialRingsNs1340 g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : IsMvpolyPolyMvpolyExistsPred8 g c p) :
    AlgOfSize (G (G g)) (polynomialRingsDef_1208 c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (artin_galois_le_lem_1256 hG g).le
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_50]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : QuotOfSize (G g) w (aeval w q) :=
    ⟨q, 1, polynomial_rings_prop_of_mvpoly_poly_lem_1090 hle hq, mvpoly_poly_eq_lem_34, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (polynomialRingsDef_336 hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact artin_galois_prop_lem_3028 hle (polynomial_rings_prop_lem_688 hΦ j)
  · exact polynomial_rings_prop_lem_174 hT hΦ hb l

theorem polynomial_rings_le_lem_1174 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (n := 2) (by omega) g

theorem core_arithmetic_le_lem_2330 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨abelian_heights_le_lem_1150 hJ' (by omega) g, le_trans ?_ (abelian_heights_le_lem_1150 hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (n := 1) (by omega) _)

end CoreArithmeticNs2600
end Corollaries.LogCotangent
