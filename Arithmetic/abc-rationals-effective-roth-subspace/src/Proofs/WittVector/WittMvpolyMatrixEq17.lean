import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittMvpolyRingHomDefs2
import Proofs.WittVector.WittMvpolySubmodule2

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_4249.AuxNs4096 (sig)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

private theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aeval_of_mvpoly_lem_85 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : aux_sym_3628 p ι S) (f : κ → MvPolynomial ι ℤ) (Q : AuxStruct4 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (aux_sym_3790 p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun k => ?_) Q
  rw [aux_sym_3628.map, aeval_eq_of_mvpoly_ring_hom_lem_11, aeval_eq_of_mvpoly_ring_hom_lem_11, aeval_eq_of_mvpoly_ring_hom_lem_11]
  congr 2
  funext i
  exact witt_lem_63 (K := K) (dep := fun _ : ι => n) z i

private theorem aux_le_lem_3584 {ι : Type} {dep : ι → ℕ} {A : AuxStruct4 K dep} {v : aux_sym_384 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : aux_sym_87 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := aux_eq_lem_6317 ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem finsupp_mem_lem_7 {ι : Type} {dep : ι → ℕ} {Q : AuxStruct4 K dep}
    (v : aux_sym_384 dep) (k : ℕ) {a : aux_sym_87 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem coeff_lem_81 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : aux_sym_3628 p (Fin 3) S) {Q : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (hQ : ev K _ (aux_sym_3591 p K m v e) Q ∈ submoduleDef_121 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (auxDef_2553 2 (m + 1)) (fun k => sig v e z (AuxNs2270.aux_sym_1303 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (aux_decl_227 m) ^ M ∣ ev K _ (aux_sym_3591 p K m v e) Q := AuxNs2270.of_mvpoly_lem_226 fun a ha => by
    have h2 : g ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (AuxNs2270.aux_sym_1303 k)) =
        sig v e y (AuxNs2270.aux_sym_1303 k) := fun y k => by
    simpa using AuxNs2270.aux_eq_lem_947 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : aux_sym_3591 p K m v e = fun k => aeval (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (AuxNs2270.aux_sym_1303 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (auxDef_2553 3 (m + 1)) z) h1
  rw [map_pow, aux_lem_23598, h3, aeval_of_mvpoly_lem_85] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem coeff_lem_32 (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    (aux_sym_3790 p (auxDef_10575 r m) K y).coeff 0 = X (auxDef_9871 y) := by
  simp [aux_sym_3790, WittVector.coeff_mk, auxDef_9871]

omit [Fact p.Prime] in
private theorem aux_eq_lem_2472 (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    auxDef_6301 p K r m y = X (auxDef_9871 y) ^ p ^ m := by
  rw [auxDef_6301, aux_sym_2528, aeval_X, coeff_lem_32]
  rfl

private theorem aux_eq_lem_11247 {y : aux_sym_5167.aux_sym_349.AuxStruct24 r} (h0 : y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275) (h1
    : y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389) :
    aux_decl_629 p K r m (X (auxDef_9871 y)) = X (auxDef_9871 y) := by
  rw [aux_decl_629, aux_lem_23598]
  change (if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 then _ else if y = aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 then _ else aux_sym_3790 p
      (auxDef_10575 r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, coeff_lem_32]

variable (p K r m) in
private def aevalDef_36 : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_10575 r m)) :=
  ![aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aeval (aux_sym_3790 p (auxDef_10575 r m) K)
      (mvpolyDef_78 r),
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval (aux_sym_3790 p (auxDef_10575 r m) K) (mvpolyDef_289
            r)]

private theorem aux_lem_27922 (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) :
    aux_decl_629 p K r m (ev K (auxDef_2553 2 (m + 1)) (auxDef_13196 p K r m) P) =
      ev K (auxDef_2553 2 (m + 1)) (aevalDef_36 p K r m + auxDef_13196 p K r m) P := by
  have h1 : auxDef_13196 p K r m = fun k => aeval (aux_sym_3790 p (auxDef_10575 r m) K)
      ((![X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * X
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389] : Fin 2 → MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [auxDef_13196]
  conv_lhs => rw [h1, aux_decl_629, aeval_of_mvpoly_lem_85]
  congr 2
  funext k
  fin_cases k <;> simp [aevalDef_36, auxDef_13196] <;> ring

private theorem aux_lem_20976 (k : Fin 2) :
    aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (auxDef_10575 r m) K (m + 1) {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} (0 :
        aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) K)) (-1) m
      (auxDef_13196 p K r m k) := by
  have h : ∀ y : aux_sym_5167.aux_sym_349.AuxStruct24 r, aux_sym_6310.aux_sym_3264 (ringHomFinsetComapDef (auxDef_10575 r m) K (m + 1) {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275,
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}
      (0 : aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) K)) (if y ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset
          (aux_sym_5167.aux_sym_349.AuxStruct24 r)) then -1 else 0) m
      (aux_sym_3790 p (auxDef_10575 r m) K y) := fun y => by
    simpa [aux_sym_3628.map] using ring_hom_mem_of_finset_lem (dep := auxDef_10575 r m) (K := K) (n := m + 1)
      {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} (0 : aux_sym_3628 p (aux_sym_5167.aux_sym_349.AuxStruct24 r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274).pow r).mul (h aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275)).aux_lem_439 (by simp)
  · exact (((h aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246).pow r).mul (h aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389)).aux_lem_439 (by simp)

private theorem aux_eq_lem_9908 (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : aux_sym_3628 p (Fin 3) (AuxStruct4 K (auxDef_10575 r m)), z 1 = aux_sym_3790 p (auxDef_10575 r m) K
        (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) ∧
      aevalDef_36 p K r m = fun k => sig v (ex r j) z (AuxNs2270.aux_sym_1303 k) := by
  set w := aux_sym_3790 p (auxDef_10575 r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r v) = w (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) ^ ex r j * c := by
    rw [aux_sym_5167.aux_sym_349.aux_sym_9569, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have aux_sym_10896 : aeval w (mvpolyDef_78 r) = aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 0) *
      (aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 1) + w aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval w
          (aux_sym_5167.aux_sym_349.aux_sym_9569 r 1) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 2)) := by
    simp [mvpolyDef_78]
  have aux_sym_8738 : aeval w (mvpolyDef_289 r) = aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 1) *
      (aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 0) - w aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aeval w
          (aux_sym_5167.aux_sym_349.aux_sym_9569 r 0) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 2)) := by
    simp [mvpolyDef_289]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (AuxStruct4 K (auxDef_10575 r m))),
      (fun k => sig 0 e ![x, y, z] (AuxNs2270.aux_sym_1303 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (AuxNs2270.aux_sym_1303 k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (AuxNs2270.aux_sym_1303 k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval w (mvpolyDef_289 r), w (aux_sym_5167.aux_sym_349.AuxStruct24.u 0 j), c * w
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r *
      (aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 1) + w aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval w
          (aux_sym_5167.aux_sym_349.aux_sym_9569 r 1) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, aevalDef_36, aux_sym_10896, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aeval w (mvpolyDef_78 r), w (aux_sym_5167.aux_sym_349.AuxStruct24.u 1 j), c *
      w aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r *
      (aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 2) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 0) - w aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aeval w
          (aux_sym_5167.aux_sym_349.aux_sym_9569 r 0) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, aevalDef_36, aux_sym_8738, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval w (mvpolyDef_289 r), w (aux_sym_5167.aux_sym_349.AuxStruct24.u 2 j), c *
      (w aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 0) * w (aux_sym_5167.aux_sym_349.AuxStruct24.q 1) + w
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * aeval w (aux_sym_5167.aux_sym_349.aux_sym_9569 r 1) *
        w (aux_sym_5167.aux_sym_349.AuxStruct24.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, aevalDef_36, aux_sym_10896, aux_sym_8738, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem aux_lem_27312 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem AuxNs1998.of_finset_finsupp_lem {s l : ℕ} {y : aux_sym_5167.aux_sym_349.AuxStruct24 r}
    (h0 : y ∉ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r))) (h1 : ∀ v j,
        y ≠ aux_sym_5167.aux_sym_349.AuxStruct24.u v j) {N : ℕ}
    {a : aux_sym_87 (auxDef_10575 r m)}
    (h : AuxNs1998 p r s l m (Finsupp.single (auxDef_9871 y) N + a)) :
    AuxNs1998 p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : aux_sym_377 p (aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)))
        (Finsupp.single (auxDef_9871 (m := m) y) N) = 0 := by
      rw [aux_sym_377, Finsupp.weight_single]
      change N • (aux_sym_5845 _ y * _) = 0
      simp [aux_sym_5845, h0]
    rwa [aux_lem_25787, e, zero_add] at h
  · have ne : auxDef_9871 (m := m) (aux_sym_5167.aux_sym_349.AuxStruct24.u v j) ≠ auxDef_9871 y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem mem_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))) (aux_sym_3628 : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ aux_sym_5976 p (aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_13196 p (aux_sym_7932 p) r m) P =
      (auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ auxDef_9942
          r s l m * aux_sym_3628) :
    ∀ a ∈ (aux_decl_629 p (aux_sym_7932 p) r m aux_sym_3628).support, AuxNs1998 p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (aux_decl_629 p (aux_sym_7932 p) r m) hE
  rw [aux_lem_27922, aux_decl_174 _ _ P subset_rfl, aux_eq_lem_2472, aux_eq_lem_2472, map_mul,
    map_pow, map_mul, map_pow, map_pow, aux_eq_lem_11247 (by simp) (by simp),
    aux_eq_lem_11247 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := finsupp_mem_lem_7 (auxDef_9871 aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274)
    (p ^ m * auxDef_9942 r s l m)
    (finsupp_mem_lem_7 (auxDef_9871 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) (p ^ m * auxDef_9942 r s
        l m) ha)
  rw [← h1] at h2
  refine .of_finset_finsupp_lem (y := aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) (N := p ^ m * auxDef_9942 r s l m)
      (by simp) (by simp)
    (.of_finset_finsupp_lem (y := aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274) (N := p ^ m * auxDef_9942 r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ aux_sym_377 p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := aux_eq_lem_6317 hI
    have h3 := AuxNs2270.aux_mem_lem_1066 (dep := auxDef_10575 r m) (fun _ => le_rfl)
      (aux_lem_20976 (p := p) (K := aux_sym_7932 p) (r := r) (m := m)) I
    rw [aux_eq_lem_9178, AlgHom.id_apply] at h3
    have h4 := aux_iff_lem_1923.1 h3 c hc
    have h5 := aux_le_lem_931 (p := p) (AuxNs2270.aux_le_lem_303 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r))) b
    rw [aux_lem_25787]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := aux_eq_lem_9908 (p := p) (K := aux_sym_7932 p) (m := m) v j
    have h3 := aux_iff_lem_488.1 ((aux_iff_lem_707.1 hP).2 v (ex r j) (by omega) (aux_lem_6415 (by omega) j).2) I
    have h4 := coeff_lem_81
      (M := (ex r j - 1) * (aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := aux_lem_27312 (T := aux_sym_5167.aux_sym_349.aux_sym_4230 m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          aux_sym_377 p 1 I)
        (by rw [aux_sym_5167.aux_sym_349.aux_sym_4230]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [aux_sym_5167.aux_sym_349.aux_sym_4230] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, coeff_lem_32, ← hb] at h4
    exact aux_le_lem_3584 (h4.mul_right _) hI

end aux_sym_4781.AuxNs2318
