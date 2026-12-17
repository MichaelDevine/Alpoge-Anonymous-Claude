import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.WittVector.WittMvpolyPoly58

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial AuxNs3197 aux_sym_5167.V.aux_sym_7037
open aux_sym_1256 (aux_sym_7932)

variable {p : ℕ} [Fact p.Prime]

private lemma eq_of_mvpoly_lem_98 {γ α R : Type} [CommRing R] (c : γ → R) (i : γ ⊕ α) (e : ℕ)
    (f : MvPolynomial (γ ⊕ α) ℤ) :
    aux_sym_5681.aux_sym_309.specialize c (X i ^ e * f) = Sum.elim
        (fun j => C (c j)) X i ^ e * aux_sym_5681.aux_sym_309.specialize c f := by
  simp [aux_sym_5681.aux_sym_309.specialize]

private lemma mvpoly_le_lem_27 {γ α R : Type} [CommRing R] (c : γ → R)
    (s : γ ⊕ α →₀ ℕ) (k : ℤ) : (aux_sym_5681.aux_sym_309.specialize c (monomial s k)).totalDegree ≤
        s.degree := by
  induction s using Finsupp.induction with
  | zero =>
    rw [monomial_zero', aux_sym_5681.aux_sym_309.specialize, aeval_C, MvPolynomial.algebraMap_apply,
        totalDegree_C]
    exact Nat.zero_le _
  | single_add i e s _ _ ih =>
    rw [monomial_single_add, eq_of_mvpoly_lem_98, map_add, Finsupp.degree_single]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [Sum.elim_inl, ← map_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [Sum.elim_inr, X_pow_eq_monomial]
      exact (totalDegree_monomial_le _ _).trans (by simp)

private lemma mvpoly_le_lem_67 {γ α R : Type} [CommRing R] (c : γ → R)
    (f : MvPolynomial (γ ⊕ α) ℤ) : (aux_sym_5681.aux_sym_309.specialize c f).totalDegree ≤ f.totalDegree := by
  classical
  rw [f.as_sum, aux_sym_5681.aux_sym_309.specialize, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  refine (mvpoly_le_lem_27 c s _).trans (le_totalDegree ?_)
  rwa [← f.as_sum]

private lemma aux_le_lem_9900 {a : ℕ} {G G' : ℕ → ℕ} (hG : AuxNs57 a G G') {n k g : ℕ} (hn : n ≤ g)
    (hk : k ≤ g) : n * k + 2 + g ≤ G' g := by
  have h_step_19720 : ∀ b, (b + 2) ^ 2 ≤ G b := fun b => calc
    (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    _ = aux_sym_6031 a b := rfl
    _ ≤ G b := hG.1.2 b
  have aux_sym_8526 : id ≤ G := fun b => calc
    b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := h_step_19720 b
  calc n * k + 2 + g ≤ (g + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hn hk]
    _ ≤ G g := h_step_19720 g
    _ ≤ G^[8] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 8 (G g)
    _ ≤ G' g := by rw [← Function.iterate_succ_apply]; exact hG.2 g

open Classical in
private theorem sum_eq_zero_of_witt_mvpoly_lem {γ σ ν ζ φ : Type} [Finite σ] [Finite ν] [Finite ζ] [Fintype φ]
    {𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ} {n k e : ℕ} {den cof : MvPolynomial (Option γ ⊕
        aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ) ℤ}
    {num : aux_sym_5681.aux_sym_309.optionDef_102 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν)
        φ) ℤ} (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1)
    (hP : aux_sym_5681.aux_sym_309.AuxNs5676 𝒜 (n * k) e den cof num) {c' : Option γ → WittVector p (aux_sym_7932 p)}
    {c : γ → WittVector p (aux_sym_7932 p)} (hc : ∀ g, c' (some g) = c' none * c g) {m : ℕ}
    {A : Fin m → AuxStruct4 (aux_sym_7932 p) fun _ : σ => n} {R : Fin m → φ → AuxStruct4 (aux_sym_7932 p) fun _ : ζ => n}
    {h : MvPolynomial σ (aux_sym_7932 p)} (he : h.totalDegree ≤ e)
    (aux_sym_1515 : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → aux_sym_3628 p ζ S),
      let c' := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g)
      (aux_sym_416 c' x 𝒜.D).coeff 0 ≠ 0 → mvpolyPolyEvalDef_8 c' x Θ 𝒜.W = 0 →
      (∀ f i, aux_sym_416 c' x 𝒜.D * Z f i = mvpolyPolyEvalDef_8 c' x Θ (𝒜.z f i)) →
      (∀ f, aux_sym_416 c' x 𝒜.D * β f = mvpolyPolyEvalDef_8 c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = aux_sym_530 (β f) (R i f) (Z f)) ∧
        ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (aux_sym_2528 p (fun _ : σ => n) _ h) =
          ∑ i, ev (aux_sym_7932 p) _ (fun l => x (.inl l)) (A i) * q i)
    (aux_sym_3375 : aux_sym_8528.wittDef_13 p (aux_sym_7932 p) n)
    {R' : Fin m → φ → aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Option ζ)} {A' : Fin m →
        aux_sym_8528.auxDef_4972 (aux_sym_7932 p) n (Option σ)}
    (hR' : ∀ i f, ∀ (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (Option ζ) S) (y : aux_sym_3628 p ζ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (aux_sym_7932 p) _ x (R' i f) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (aux_sym_7932 p) _ y (R i f))
    (hA' : ∀ i, ∀ (S : Type) [Field S] [Algebra (aux_sym_7932 p) S] (x : aux_sym_3628 p (Option σ) S) (y : aux_sym_3628 p σ S),
      (x none).coeff 0 ≠ 0 → (∀ w, x (some w) = x none * y w) →
      ev (aux_sym_7932 p) _ x (A' i) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev (aux_sym_7932 p) _ y (A i))
    (S : Type) [Field S] [IsAlgClosed S] [Algebra (aux_sym_7932 p) S]
    (x : aux_sym_3628 p (aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ ⊕ aux_sym_5681.aux_sym_309.optionDef_102 ζ φ) S)
    (h0 : (aux_sym_8528.wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c' den)).coeff 0 ≠ 0)
    (hrel : ∀ l, aux_sym_8528.wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c' den) * x (.inr
        l) =
      aux_sym_8528.wittMvpolyRingHomDef p _ (x ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c' (num l))) :
    (∀ i, ev (aux_sym_7932 p) _ x (aux_sym_5681.aux_sym_309.optionDef_148 p _ n (R' i) -
      aux_sym_5681.aux_sym_309.auxDef_7583 p _ n (.inl (.inr (.inr 0))) * aux_sym_5681.aux_sym_309.optionDef_149 p _ n (R'
          i)) = 0) ∧
    ev (aux_sym_7932 p) _ x (aux_sym_8528.coeffDef_10 p _ n (β := aux_sym_5681.aux_sym_309.optionDef_102 ζ φ)
        (aux_sym_5681.aux_sym_309.specialize c' den) *
        aux_sym_2528 p _ _ (rename
                (fun s => Sum.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_sym_167 s))
                    (aux_sym_5681.aux_sym_309.aux_sym_45 e h)) -
      ∑ i, aux_sym_8528.aux_decl_258 p _ n Sum.inl (aux_sym_5681.aux_sym_309.auxDef_1304 p _ n c' cof (A' i)) *
          aux_sym_5681.aux_sym_309.optionDef_148 p _ n (R' i)) =
        0 := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ν
  have := Fintype.ofFinite ζ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
  simp only [aux_sym_5681.aux_sym_309.witt_alg_hom_of_mvpoly_lem_5] at h0 hrel
  set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c' g)
    with h_step_13127
  set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (aux_sym_7932 p) S) (c g) with hcc
  have hden : IsUnit (aux_sym_416 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
  obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
  obtain ⟨h_step_2604, h_step_7920⟩ := hN.exists_left_inv
  have h_step_53345 : h_step_2604 * x (.inl (.inl none)) = 1 := h_step_7920
  set t : σ ⊕ ν → WittVector p S := fun l => h_step_2604 * x (.inl (.inl (some l))) with h_step_26333
  have h_step_35289 : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
  have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
    simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * h_step_53345
  have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
  set Θ : WittVector p S := -aux_sym_416 cc t (𝒜.W.coeff 0) with h_step_22945
  have hΘ : mvpolyPolyEvalDef_8 cc t Θ 𝒜.W = 0 := by
    rw [mvpolyPolyEvalDef_8, 𝒜.monic.eq_X_add_C hW]
    simp [h_step_22945]
  obtain ⟨hunit, aux_sym_8526, h_step_17762⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ h_step_35289 ht hΘ
  obtain ⟨-, -, hD, hB, h_step_13830, -, -⟩ := hunit.1 hden
  obtain ⟨hz, aux_sym_4735⟩ := (h_step_17762 hden (x ∘ Sum.inr)).1 hrel
  simp only [Function.comp_apply] at hz aux_sym_4735 aux_sym_8526 h_step_13830
  obtain ⟨h_step_20719, h_step_12262⟩ := hD.exists_left_inv
  obtain ⟨q, hq, h_step_36923⟩ := aux_sym_1515 S t Θ (fun f => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f))
    (fun f j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j))
        (aux_sym_5681.aux_sym_309.coeff_ne_zero_of_witt_lem hD) hΘ
    (fun f j => aux_sym_5681.aux_sym_309.aux_eq_lem_7217 h_step_12262 _)
        (fun f => aux_sym_5681.aux_sym_309.aux_eq_lem_7217 h_step_12262 _)
  have hQ : ∀ i f, q i = aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) *
      ev (aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f) := fun i f => by
    rw [hq i f, aux_sym_530, aux_sym_5681.aux_sym_309.coeff_eq_of_witt_lem_25]
  have h_step_22276 : ∀ f b j, x (.inr (some (f, b, j))) =
      x (.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f b)) * (h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f
          j)) := fun f b j => by
    linear_combination h_step_20719 * hz f b j - x (.inr (some (f, b, j))) * h_step_12262
  have h_step_37551 : ∀ i f b, ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 b f) (R' i
      f)) =
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f b))) ^ (n * k) *
        ev (aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
    rw [(aux_sym_3375 _ (aux_sym_5681.aux_sym_309.aux_injective_lem_285 b f)).2.2.1 S x]
    exact hR' i f S (x ∘ aux_sym_5681.aux_sym_309.aux_sym_7033 b f) _ (aux_sym_5681.aux_sym_309.coeff_ne_zero_of_witt_lem (h_step_13830 f
        b)) (fun j => h_step_22276 f b j)
  have hd : aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S h_step_20719 * aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cc t 𝒜.D)
      = 1 := by
    rw [← map_mul, h_step_12262, map_one]
  have aux_sym_5369 : ∀ i f b, ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 b f) (R' i
      f)) *
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f b))) ^ (n * k) *
          aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cc t 𝒜.D) * q i :=
      fun i f b => by
    rw [h_step_37551, hQ i f, map_mul]
    linear_combination -(aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_decl_360 f
        b))) ^ (n * k) *
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) *
      ev (aux_sym_7932 p) _ (fun j => h_step_20719 * mvpolyPolyEvalDef_8 cc t Θ (𝒜.z f j)) (R i f)) * hd
  have hL : ∀ i (j : Fin 4) b, (∑ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 b f) (R' i f))) *
        ∏ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_5681.aux_sym_309.auxDef_8776 (n * k) (x ∘ Sum.inl) (aux_sym_416
          cc t 𝒜.D)
          (fun f => mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) j b) * q i := fun i j b => by
    simp only [aux_sym_5681.aux_sym_309.auxDef_8776, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    linear_combination (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
      ∏ f' ∈ Finset.univ.erase f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f')))
          * aux_sym_5369 i f b
  have aux_sym_8200 : ∏ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S)).ne_zero
  have h_step_8508 := congrArg (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S) aux_sym_4735
  have h_step_16967 := congrArg (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S) aux_sym_8526
  simp only [map_mul, map_add, map_pow, map_prod] at h_step_8508 h_step_16967
  have h_step_28025 : ∀ i (j : Fin 4) b, ev (aux_sym_7932 p) _ x (aux_sym_5681.aux_sym_309.sumDef_153 p _ n (ι := σ ⊕ ν) j b (R'
      i)) =
      ∑ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 b f) (R' i f)) :=
            fun i j b => by
    simp only [aux_sym_5681.aux_sym_309.sumDef_153, map_sum, map_mul, aux_sym_5681.aux_sym_309.aux_eq_lem_2330 hn]
  refine ⟨fun i => ?_, ?_⟩
  · rw [map_sub, map_mul, aux_sym_5681.aux_sym_309.optionDef_148, aux_sym_5681.aux_sym_309.optionDef_149, map_mul, map_add,
      map_mul, h_step_28025, h_step_28025,
      aux_sym_5681.aux_sym_309.aux_eq_lem_2330 hn, aux_sym_5681.aux_sym_309.aux_eq_lem_2330 hn, aux_sym_5681.aux_sym_309.aux_eq_lem_2330 hn]
    refine (mul_left_inj' aux_sym_8200).1 ?_
    rw [zero_mul]
    linear_combination aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
      aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 0)))) * aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inr
          none)) * hL i 2 true +
      q i * h_step_8508
  ·
    have h_step_40096 : ev (aux_sym_7932 p) _ x (aux_sym_8528.coeffDef_10 p _ n (β := aux_sym_5681.aux_sym_309.optionDef_102 ζ
        φ) (aux_sym_5681.aux_sym_309.specialize c' den)) =
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) den) := by
      rw [aux_sym_8528.coeffDef_10, map_pow, aux_sym_5681.aux_sym_309.coeff_of_witt_mvpoly_lem_2 hn Sum.inl,
          aux_sym_5681.aux_sym_309.witt_alg_hom_of_mvpoly_lem_5]
      rfl
    have h_step_29025 := aux_sym_5681.aux_sym_309.of_mvpoly_lem_300 (K := aux_sym_7932 p) hn (fun l => t (.inl l)) h
    have h_step_15420 : ev (aux_sym_7932 p)
        (fun _ : aux_sym_5681.aux_sym_309.aux_sym_758 (σ ⊕ ν) φ ⊕ aux_sym_5681.aux_sym_309.optionDef_102 ζ φ => n) x
        (aux_sym_2528 p _ _ (rename
            (fun s => Sum.inl (aux_sym_5681.aux_sym_309.aux_sym_758.aux_sym_167 s))
                (aux_sym_5681.aux_sym_309.aux_sym_45 e h))) =
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (aux_sym_7932 p) _
            (fun l => t (.inl l)) (A i) *
          q i := by
      rw [aux_sym_5681.aux_sym_309.of_mvpoly_lem_300 hn, aeval_rename,
        aux_sym_5681.aux_sym_309.aeval_eq_lem_106 he _
            (fun l => aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (t (.inl l))) (fun l => by
        change aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl (some (.inl l))))) =
          aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl none))) * aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (t (.inl
              l))
        rw [ht', map_mul])]
      rw [← h_step_29025, h_step_36923]
      rfl
    have hAv : ∀ i, ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n Sum.inl (aux_sym_5681.aux_sym_309.auxDef_1304
        p _ n c' cof (A' i))) =
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
          (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (aux_sym_7932 p) _ (fun l => t (.inl l)) (A i)) := fun i => by
      rw [(aux_sym_3375 _ Sum.inl_injective).2.2.1, aux_sym_5681.aux_sym_309.auxDef_1304, map_mul, map_pow,
        aux_sym_5681.aux_sym_309.coeff_of_witt_mvpoly_lem_2 hn
            (fun a => a), (aux_sym_3375 _ aux_sym_5681.aux_sym_309.aux_injective_lem_175).2.2.1,
        aux_sym_5681.aux_sym_309.witt_alg_hom_of_mvpoly_lem_5,
        hA' i S ((x ∘ Sum.inl) ∘ aux_sym_5681.aux_sym_309.aux_sym_758.aux_sym_167)
            (fun l => t (.inl l)) (aux_sym_5681.aux_sym_309.coeff_ne_zero_of_witt_lem hN)
          (fun l => ht' (.inl l))]
      rfl
    rw [map_sub, map_mul, h_step_40096, h_step_15420, map_sum]
    simp only [map_mul, hAv, aux_sym_5681.aux_sym_309.optionDef_148, aux_sym_5681.aux_sym_309.aux_eq_lem_2330 hn, h_step_28025]
    refine (mul_left_inj' aux_sym_8200).1 ?_
    rw [zero_mul]
    have hs : (∑ i, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
          (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (aux_sym_7932 p) _
              (fun l => t (.inl l)) (A i)) *
                  (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) *
          ∑ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inl (f, 2))))) *
            ev (aux_sym_7932 p) _ x (aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 true f) (R' i f))))
                *
          ∏ f, aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) =
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) * aux_sym_5681.aux_sym_309.wittRingHomDef_4 p
            n S (x (.inl (.inl none))) ^ (n * k) *
          aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1)))) * aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S
              (aux_sym_5681.aux_sym_309.auxDef_8776 (n * k) (x ∘ Sum.inl)
            (aux_sym_416 cc t 𝒜.D) (fun f => mvpolyPolyEvalDef_8 cc t Θ (𝒜.β f)) 2 true) *
          ∑ i, ev (aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * q i := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (aux_sym_416 cS (x ∘ Sum.inl) cof) *
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inl none))) ^ (n * k) * ev (aux_sym_7932 p) _
            (fun l => t (.inl l)) (A i) *
        aux_sym_5681.aux_sym_309.wittRingHomDef_4 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
    linear_combination (∑ i, ev (aux_sym_7932 p) _ (fun l => t (.inl l)) (A i) * q i) * h_step_16967 - hs

theorem AuxNs4522.aux_lem_8618 : AuxNs3273 wittPolyPrimeDef_16 := by
  intro a G G' hG γ σ ν ζ φ _ _ _ _ _ 𝒜 n k e g den cof num hn hW hP hg _ _ h_step_26664 _
    p _ c' c hc h_step_41495 τ s s' hs hτ k'' hk''
  obtain ⟨m, A, R, h, h0, he, h_step_10155, aux_sym_1515⟩ := h_step_41495
  have hk : ((n * k + 2 + g : ℕ) : ℝ) ≤ k'' := by
    exact_mod_cast (aux_le_lem_9900 hG (by omega) (by omega)).trans hk''
  have aux_sym_3375 : aux_sym_8528.wittDef_13 p (aux_sym_7932 p) n := AuxNs5543.aux_sym_6574 p (aux_sym_7932 p) n
  have h_step_45022 : aux_sym_8528.auxDef_2661 p (aux_sym_7932 p) n := AuxNs5543.clear p (aux_sym_7932 p) n
  choose R' hR' using fun i f => h_step_45022 (ζ := ζ) k (R i f) hn ((h_step_10155 i).2 f)
  choose A' hA' using fun i => h_step_45022 (ζ := σ) k (A i) hn (h_step_10155 i).1
  have key := sum_eq_zero_of_witt_mvpoly_lem hn hW hP hc he aux_sym_1515 aux_sym_3375
    (fun i f => (hR' i f).2.2) (fun i => (hA' i).2.2)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have aux_sym_6804 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_2555 : ∀ i f b, aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 (ι := σ ⊕ ν) b f) (R'
      i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_7932 p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (aux_sym_3375 _ (aux_sym_5681.aux_sym_309.aux_injective_lem_285 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' i f).1)
  have h_step_39682 : ∀ i j b, aux_sym_5681.aux_sym_309.sumDef_153 p (aux_sym_7932 p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_7932 p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_sym_5681.aux_sym_309.aux_mem_lem_1088 hn _) (h_step_2555 i f b)
  have h_step_8181 : ∀ i f, aux_sym_8528.aux_decl_258 p _ n (aux_sym_5681.aux_sym_309.aux_sym_7033 (ι := σ ⊕ ν) true f) (R'
      i f) ∈
      submoduleDef_45 p (fun _ => n) (aux_sym_7932 p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (aux_sym_3375 _ (aux_sym_5681.aux_sym_309.aux_injective_lem_285 true f)).1 τ _ _
        (aux_sym_5681.aux_sym_309.aux_mem_lem_2085 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  refine ⟨m,
      fun i => aux_sym_5681.aux_sym_309.optionDef_148 p _ n (R' i), fun i =>
          aux_sym_5681.aux_sym_309.optionDef_149 p _ n (R' i),
    fun i => aux_sym_5681.aux_sym_309.auxDef_1304 p _ n c' cof (A' i), aux_sym_5681.aux_sym_309.aux_sym_45 e h,
        fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aux_sym_5681.aux_sym_309.ne_zero_of_mvpoly_lem_31 he h0, aux_sym_5681.aux_sym_309.aux_sym_301 he,
    aux_sym_5681.aux_sym_309.of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_sym_5681.aux_sym_309.aux_mem_lem_555 hn τ _)
        (Submodule.sum_mem _ fun f _ =>
      aux_sym_3570 (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_5681.aux_sym_309.aux_mem_lem_555 hn τ _) (hτ f).2.1)
          (h_step_8181 i f))) (le_of_eq ?_)
    ring
  · exact aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_sym_5681.aux_sym_309.aux_mem_lem_1088 hn _) (h_step_39682 i 2
      true)) (by linarith)
  · exact add_mem (aux_sym_5681.aux_sym_309.aux_sym_3449 (h_step_39682 i 3 false) (by linarith))
      (aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_sym_5681.aux_sym_309.aux_mem_lem_1088 hn _) (h_step_39682 i 2
          true)) (by linarith))
  · refine aux_sym_5681.aux_sym_309.aux_sym_3449 (aux_sym_3570 (aux_sym_5681.aux_sym_309.coeff_mem_of_witt_mvpoly_lem_5 hn _)
      ((aux_sym_3375 _ aux_sym_5681.aux_sym_309.aux_injective_lem_175).1 1 _ _ (by
        rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hA' i).1))) ?_
    have : ((aux_sym_5681.aux_sym_309.specialize c' cof).totalDegree : ℝ) ≤ g := by
      exact_mod_cast (mvpoly_le_lem_67 c' cof).trans h_step_26664.1
    linarith
  · exact aux_sym_5681.aux_sym_309.of_witt_mvpoly_lem_8 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end aux_sym_4781.aux_sym_9190.AuxNs896
