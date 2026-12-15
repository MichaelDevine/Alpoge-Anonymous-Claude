module
public import Proofs.ArtinGalois.ArtinGaloisNs1512ArtinGaloisNs1618
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs1512
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section ArtinGaloisNs1996
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure ArtinGaloisNs524 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  schemes_curves_eq_lem_1624 : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  convex_measure_ne_zero_lem_76 : Q ≠ 0
  polynomial_rings_iff_lem_178 : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  prop_fld_2028 : ∀ l l' a, ArtinGaloisNs1618 n (c * A) (T l l' a)
  val_fld_3772 : ArtinGaloisNs1618 n (c * A) Q
  prop_fld_544 : ∀ i a, ArtinGaloisNs1618 n (c * A) (e i a)

def ArtinGaloisNs524.v {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def combinatorics_graph_eq_lem_2160 (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem ArtinGaloisNs1618.mvpolyPolyDef_818 {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : ArtinGaloisNs1618 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : ArtinGaloisNs1618 d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem ArtinGaloisNs1618.tensorLiouvilleDef_168 {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : ArtinGaloisNs1618 (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : ArtinGaloisNs1618 (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    ArtinGaloisNs1618 ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (artin_galois_prop_lem_1104 hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_hyp_14286 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem ArtinGaloisNs1618.sum_mem_of_card_lem {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, ArtinGaloisNs1618 d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    ArtinGaloisNs1618 d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (card_sum_mem_lem_42 s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_hyp_14286 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem ArtinGaloisNs1618.deriv_prop_lem_64 {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : ArtinGaloisNs1618 (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    ArtinGaloisNs1618 (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (deriv_prop_lem_62 hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_hyp_14286 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem ArtinGaloisNs1618.artin_galois_prop_lem_2290 {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : ArtinGaloisNs1618 d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : ArtinGaloisNs1618 d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    ArtinGaloisNs1618 d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (artin_galois_prop_lem_234 hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_hyp_14286 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem ArtinGaloisNs1618.artin_galois_prop_lem_472 {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : ArtinGaloisNs1618 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (polynomial_rings_eq_lem_5740 : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : ArtinGaloisNs1618 d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel polynomial_rings_eq_lem_5740] at h2
  exact_mod_cast h2

theorem ArtinGaloisNs1618.artin_galois_prop_lem_1428 {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : ArtinGaloisNs1618 d h p) : ArtinGaloisNs1618 d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using artin_galois_prop_lem_1772 hp

theorem ArtinGaloisNs3166.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : ArtinGaloisNs3166 F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    ArtinGaloisNs3166 F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def ArtinGaloisNs524.CoreArithmeticNs3744 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem ArtinGaloisNs524.sum_eq_lem_298 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.CoreArithmeticNs3744 i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.polynomial_rings_iff_lem_178 i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.CoreArithmeticNs3744 i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [ArtinGaloisNs524.CoreArithmeticNs3744, map_sum, map_mul, Finset.sum_mul]

def ArtinGaloisNs524.matrix_linear_eq_lem_192 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.CoreArithmeticNs3744 i a₁ a

theorem ArtinGaloisNs524.convex_measure_le_lem_4 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.matrix_linear_eq_lem_192 P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.CoreArithmeticNs3744 i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.sum_eq_lem_298, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [ArtinGaloisNs524.matrix_linear_eq_lem_192, map_sum, map_mul, Finset.sum_mul]

def ArtinGaloisNs524.PolynomialRingsNs606 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.matrix_linear_eq_lem_192 (𝓒.matrix_linear_eq_lem_192 (𝓒.CoreArithmeticNs3744 i.1 l) i.2.1) i.2.2

theorem ArtinGaloisNs524.sum_eq_lem_448 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * artinGaloisDef_1380 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.PolynomialRingsNs606 i l a) * 𝓒.b a := by
  rw [ArtinGaloisNs524.PolynomialRingsNs606, ← 𝓒.convex_measure_le_lem_4, ← 𝓒.convex_measure_le_lem_4, ← 𝓒.sum_eq_lem_298]
  simp only [artinGaloisDef_1380, map_mul]; ring

def ArtinGaloisNs524.artinGaloisDef_876 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem ArtinGaloisNs524.sum_eq_lem_162 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.artinGaloisDef_876 P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.schemes_curves_eq_lem_1624, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.polynomial_rings_iff_lem_178 (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.artinGaloisDef_876 P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ArtinGaloisNs524.artinGaloisDef_876, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def ArtinGaloisNs524.artinGaloisDef_750 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem ArtinGaloisNs524.sum_eq_lem_292 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.artinGaloisDef_750 P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [ArtinGaloisNs524.artinGaloisDef_750, map_sum, map_mul, Finset.sum_mul]

def ArtinGaloisNs524.artinGaloisDef_1378 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.artinGaloisDef_750 P (𝓒.artinGaloisDef_876 P') a - 𝓒.artinGaloisDef_750 P' (𝓒.artinGaloisDef_876 P) a

theorem ArtinGaloisNs524.sum_eq_lem_1452 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.artinGaloisDef_1378 P P' a) * 𝓒.b a := by
  have e1 := 𝓒.sum_eq_lem_292 P (𝓒.artinGaloisDef_876 P')
  have e2 := 𝓒.sum_eq_lem_292 P' (𝓒.artinGaloisDef_876 P)
  rw [← hσ, ← 𝓒.sum_eq_lem_162 σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.sum_eq_lem_162 σ P hσ] at e2
  simp only [ArtinGaloisNs524.artinGaloisDef_1378, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem ArtinGaloisNs1618.artin_galois_prop_lem_1714 {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : ArtinGaloisNs1618 n (c * A) p) : ArtinGaloisNs1618 (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem ArtinGaloisNs524.artin_galois_prop_lem_966 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    ArtinGaloisNs1618 (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.CoreArithmeticNs3744 i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := ArtinGaloisNs1618.sum_mem_of_card_lem (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => ArtinGaloisNs1618.tensorLiouvilleDef_168 hA (by omega) hβ ((𝓒.prop_fld_544 i a').artin_galois_prop_lem_1714 hA (by omega))
      ((𝓒.prop_fld_2028 l a' a).artin_galois_prop_lem_1714 hA (by omega)))
  exact h.mvpolyPolyDef_818 hA (by omega) (by norm_num) (by norm_num) hβ

theorem ArtinGaloisNs524.artin_galois_prop_lem_2342 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, ArtinGaloisNs1618 (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    ArtinGaloisNs1618 ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.matrix_linear_eq_lem_192 P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact ArtinGaloisNs1618.sum_mem_of_card_lem (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => ArtinGaloisNs1618.tensorLiouvilleDef_168 hA (by omega) hβ (hP a₁)
      ((𝓒.artin_galois_prop_lem_966 hA i a₁ a).mvpolyPolyDef_818 hA le_rfl le_rfl hk hβ))

theorem ArtinGaloisNs524.artin_galois_prop_lem_380 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, ArtinGaloisNs1618 n (c * A) (P a)) (a : Fin M) :
    ArtinGaloisNs1618 (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.artinGaloisDef_876 P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).artin_galois_prop_lem_1714 hA hc
  have CoreArithmeticNs1878 := 𝓒.val_fld_3772.artin_galois_prop_lem_1714 hA hc
  have IsValProdExistsPred := CoreArithmeticNs1878.mvpolyPolyDef_818 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have BinaryPolynomial := (hP1 a).mvpolyPolyDef_818 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have coeffDef_30 := ((hP1 a).deriv_prop_lem_64 hA hn hβ).mvpolyPolyDef_818 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have logSumDef_26 := (CoreArithmeticNs1878.deriv_prop_lem_64 hA hn hβ).mvpolyPolyDef_818 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ IsValProdExistsPred coeffDef_30).mvpolyPolyDef_818 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have log_sum_prod_exists_lem := (ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ logSumDef_26 BinaryPolynomial).mvpolyPolyDef_818 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := ArtinGaloisNs1618.artin_galois_prop_lem_1428 𝓒.ε_eq (ArtinGaloisNs1618.artin_galois_prop_lem_2290 hA hβ m1 log_sum_prod_exists_lem)
  have A2 := (ArtinGaloisNs1618.sum_mem_of_card_lem (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ (hP1 l)
      ((𝓒.prop_fld_544 (some l) a).artin_galois_prop_lem_1714 hA hc))).mvpolyPolyDef_818 hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := ArtinGaloisNs1618.artin_galois_prop_lem_2290 hA hβ A1 (artin_galois_prop_lem_1772 A2)
  simp only [ArtinGaloisNs524.artinGaloisDef_876]
  rw [← sub_neg_eq_add]
  exact h.mvpolyPolyDef_818 hA le_rfl (by norm_num) le_rfl hβ

theorem ArtinGaloisNs524.artin_galois_prop_lem_2886 {M n c : ℕ} {A : ℝ} (𝓒 : ArtinGaloisNs524 F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, ArtinGaloisNs1618 n (c * A) (P a))
    (hP' : ∀ a, ArtinGaloisNs1618 n (c * A) (P' a)) (a : Fin M) :
    ArtinGaloisNs1618 (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.artinGaloisDef_1378 P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, ArtinGaloisNs1618 n (c * A) (R a)) →
      (∀ a, ArtinGaloisNs1618 n (c * A) (R' a)) →
      ArtinGaloisNs1618 (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.artinGaloisDef_750 R (𝓒.artinGaloisDef_876 R') a) := by
    intro R R' hR hR'
    have h := ArtinGaloisNs1618.sum_mem_of_card_lem (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => ArtinGaloisNs1618.sum_mem_of_card_lem (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ
          ((ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ
            (((hR l).artin_galois_prop_lem_1714 hA hc).mvpolyPolyDef_818 hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.artin_galois_prop_lem_380 hA hR' l')).mvpolyPolyDef_818 hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.prop_fld_2028 l l' a).artin_galois_prop_lem_1714 hA hc).mvpolyPolyDef_818 hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.mvpolyPolyDef_818 hA (by omega) (by norm_num) (by norm_num) hβ
  exact (ArtinGaloisNs1618.artin_galois_prop_lem_2290 hA hβ (hmul hP hP') (hmul hP' hP)).mvpolyPolyDef_818 hA le_rfl (by norm_num)
    le_rfl hβ

theorem artin_galois_le_lem_1222 {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem artin_galois_le_lem_2280 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_le_hyp_13660 : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_le_hyp_4630 : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_hyp_13660 17)
  have IsConvexMeasureExistsPred82 : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) h_le_hyp_4630
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem artin_galois_le_lem_1386 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_le_hyp_13660 : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_norm_lt_hyp_10 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_hyp_13660 15)
  have IsConvexMeasureExistsPred82 : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) h_norm_lt_hyp_10
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem ArtinGaloisNs524.artin_galois_prop_of_sum_lem_20 (hS : MatrixStruct74) {M n c : ℕ} {A : ℝ}
    (𝓒 : ArtinGaloisNs524 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (val_fld_2306 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (val_fld_2306 a) * 𝓒.b a)
    (log_height_finrank_log_le_lem_8 : ∀ a, ArtinGaloisNs1618 n (c * A) (val_fld_2306 a)) (hex : ∃ n' h', ArtinGaloisNs3166 F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    ArtinGaloisNs3166 F 𝓒.x 𝓒.b (combinatorics_graph_eq_lem_2160 M n c)
      ((((combinatorics_graph_eq_lem_2160 M n c + 2) ^ (combinatorics_graph_eq_lem_2160 M n c + 2) : ℕ) : ℝ) *
        (1 + combinatorics_graph_eq_lem_2160 M n c * A)) 𝓒.v σ := by
  have h_le_hyp_13660 : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := abs_mem_of_submodule_matrix_lem hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.convex_measure_ne_zero_lem_76 𝓒.CoreArithmeticNs3744 val_fld_2306 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.val_fld_3772.artin_galois_prop_lem_1714 hA hc).artin_galois_prop_lem_472 hA (by omega) (by norm_num) (by norm_num) h_le_hyp_13660)
    (fun i l a => (𝓒.artin_galois_prop_lem_966 hA i l a).artin_galois_prop_lem_472 hA le_rfl (by norm_num) (by norm_num) h_le_hyp_13660)
    (fun a => ((log_height_finrank_log_le_lem_8 a).artin_galois_prop_lem_1714 hA hc).artin_galois_prop_lem_472 hA (by omega) (by norm_num) (by norm_num) h_le_hyp_13660)
    𝓒.sum_eq_lem_298 hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, core_arithmetic_eq_lem_23628⟩ := artin_galois_le_lem_2280 (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    h_le_hyp_13660
  refine hgl.mono hd (artin_galois_le_lem_1222 hA ?_ core_arithmetic_eq_lem_23628)
  simpa only [Fintype.card_option, Fintype.card_fin, combinatorics_graph_eq_lem_2160] using hs

theorem ArtinGaloisNs524.artin_galois_prop_of_sum_lem_34 (hS : MatrixStruct74) {M n c : ℕ} {A : ℝ}
    (𝓒 : ArtinGaloisNs524 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (val_fld_2306 h_step_hyp_62456 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (val_fld_2306 a) * 𝓒.b a)
    (h_step_hyp_43934 : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (h_step_hyp_62456 a) * 𝓒.b a)
    (log_height_finrank_log_le_lem_8 : ∀ a, ArtinGaloisNs1618 n (c * A) (val_fld_2306 a)) (hsz' : ∀ a, ArtinGaloisNs1618 n (c * A) (h_step_hyp_62456 a))
    (hex : ∃ n' h', ArtinGaloisNs3166 F 𝓒.x 𝓒.b n' h' (artinGaloisDef_1380 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    ArtinGaloisNs3166 F 𝓒.x 𝓒.b (combinatorics_graph_eq_lem_2160 M n c)
      ((((combinatorics_graph_eq_lem_2160 M n c + 2) ^ (combinatorics_graph_eq_lem_2160 M n c + 2) : ℕ) : ℝ) *
        (1 + combinatorics_graph_eq_lem_2160 M n c * A)) (artinGaloisDef_1380 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have h_le_hyp_13660 : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have witt_subspace_eq_lem_336 := 𝓒.val_fld_3772.artin_galois_prop_lem_1714 hA hc
  have core_arithmetic_exists_lem_182 := (ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ witt_subspace_eq_lem_336 witt_subspace_eq_lem_336).mvpolyPolyDef_818 hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have matrix_linear_ne_zero_lem_334 := ArtinGaloisNs1618.tensorLiouvilleDef_168 hA hn hβ core_arithmetic_exists_lem_182
    (witt_subspace_eq_lem_336.mvpolyPolyDef_818 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have val_fld_2138 : ∀ i l a, ArtinGaloisNs1618 (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.PolynomialRingsNs606 i l a) := by
    intro i l a
    have s2 := 𝓒.artin_galois_prop_lem_2342 hA (le_refl 3) (fun a => 𝓒.artin_galois_prop_lem_966 hA i.1 l a) i.2.1
    have witt_subspace_eq_lem_2272 := 𝓒.artin_galois_prop_lem_2342 hA (by norm_num) s2 i.2.2 a
    exact witt_subspace_eq_lem_2272.artin_galois_prop_lem_472 hA (by omega) (by norm_num) (by norm_num) h_le_hyp_13660
  have hgl := abs_mem_of_submodule_matrix_lem hS 𝓒.x 𝓒.b 𝓒.indep hM (artinGaloisDef_1380 𝓒.v) (none, none, none)
    (by simp [artinGaloisDef_1380, ArtinGaloisNs524.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.convex_measure_ne_zero_lem_76 𝓒.convex_measure_ne_zero_lem_76) 𝓒.convex_measure_ne_zero_lem_76) 𝓒.PolynomialRingsNs606 (𝓒.artinGaloisDef_1378 val_fld_2306 h_step_hyp_62456) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (matrix_linear_ne_zero_lem_334.artin_galois_prop_lem_472 hA (by omega) (by norm_num) (by norm_num) h_le_hyp_13660) val_fld_2138
    (fun a => (𝓒.artin_galois_prop_lem_2886 hA log_height_finrank_log_le_lem_8 hsz' a).artin_galois_prop_lem_472 hA (by omega) (by norm_num)
      (by norm_num) h_le_hyp_13660)
    𝓒.sum_eq_lem_448 (𝓒.sum_eq_lem_1452 σ σ' val_fld_2306 h_step_hyp_62456 hfσ h_step_hyp_43934) ⟨C', hfC⟩
  obtain ⟨hd, hs, h_norm_lt_hyp_10⟩ := artin_galois_le_lem_1386 (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) h_le_hyp_13660
  refine hgl.mono hd (artin_galois_le_lem_1222 hA ?_ h_norm_lt_hyp_10)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, combinatorics_graph_eq_lem_2160] using hs

end ArtinGaloisNs1996

end Corollaries.Curves.ArtinGaloisNs1512
