import Proofs.MvPolynomial.MvpolySubmoduleAlgHom13
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq4
import Proofs.WittVector.WittMvpolyRingHomDefs2
import Proofs.WittVector.WittMvpolyRingHom7

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open aux_sym_4249.AuxNs4096 (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem aeval_of_mvpoly_lem_11 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem aeval_of_mvpoly_lem_102 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : aux_sym_3628 p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : AuxStruct4 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (aux_sym_3790 p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun k => ?_) Q
  rw [aux_sym_3628.map, aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11]
  congr 2
  funext i
  exact witt_lem_63 (K := K) (dep := fun _ : ι => n) z i

private theorem aux_le_lem_3584 {ι : Type} {dep : ι → ℕ} {A : AuxStruct4 K dep} {v : aux_sym_384 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : aux_sym_87 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := aux_eq_lem_6317 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem finsupp_mem_lem_7 {ι : Type} {dep : ι → ℕ} {Q : AuxStruct4 K dep}
    (v : aux_sym_384 dep) (k : ℕ) {a : aux_sym_87 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem coeff_lem_83 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : aux_sym_3628 p (Fin 3) S) {Q : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (hQ : ev K _ (aux_sym_3591 p K m v e) Q ∈ submoduleDef_121 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (auxDef_2553 2 (m + 1)) (fun k => sig v e z (AuxNs2270.aux_sym_1303 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (aux_decl_227 m) ^ M ∣ ev K _ (aux_sym_3591 p K m v e) Q := AuxNs2270.of_mvpoly_lem_226 fun a ha => by
    have h2 : g ≤ (a (aux_decl_227 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (auxDef_2553 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (AuxNs2270.aux_sym_1303 k)) =
        sig v e y (AuxNs2270.aux_sym_1303 k) := by
    intro A _ y k
    simpa using AuxNs2270.aux_eq_lem_947 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : aux_sym_3591 p K m v e = fun k => aeval (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (AuxNs2270.aux_sym_1303 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, aux_lem_23598, h3, aeval_of_mvpoly_lem_102] at h2
  simp only [key] at h2
  exact h2

private theorem aux_eq_lem_15158 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (AuxNs2270.aux_sym_1303 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (AuxNs2270.aux_sym_1303 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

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

private theorem aux_ne_lem_103 :
    (auxDef_9871 (m := m) (aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 : aux_sym_5167.aux_sym_349.AuxStruct24 r)) ≠ auxDef_9871
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 := by
  intro h
  have := congrArg (fun v : aux_sym_384 (auxDef_10575 r m) => v.1.1) h
  simp [auxDef_9871] at this

private theorem aux_lem_24103 {M : ℕ} {g : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (aux_sym_6589 : P ∈ submoduleComapIInfDef_2 p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (auxDef_9871 aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274) ^ M ∣ ev K (auxDef_2553 2 (m + 1)) (auxDef_13196 p K r m) P := by
  have h0 := aux_iff_lem_488.1 aux_sym_6589 0
  have hd : aux_sym_377 p (1 : Fin 2 → ℝ) (0 : aux_sym_87 (auxDef_2553 2 (m + 1))) = 0 := map_zero _
  rw [aux_lem_13119, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_lem_83 (![auxDef_13196 p K r m 1, aux_sym_3790 p (auxDef_10575 r m) K
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274,
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275] : aux_sym_3628 p (Fin 3) (AuxStruct4 K (auxDef_10575 r m))) h0 hM
  rw [(aux_eq_lem_15158 r _ _ _).1] at h
  rw [← coeff_lem_32 (p := p) (K := K)]
  exact h

private theorem aux_lem_24017 {M : ℕ} {g : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (aux_sym_6589 : P ∈ submoduleComapIInfDef_2 p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (auxDef_9871 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ M ∣ ev K (auxDef_2553 2 (m + 1)) (auxDef_13196 p K r m) P := by
  have h0 := aux_iff_lem_488.1 aux_sym_6589 0
  have hd : aux_sym_377 p (1 : Fin 2 → ℝ) (0 : aux_sym_87 (auxDef_2553 2 (m + 1))) = 0 := map_zero _
  rw [aux_lem_13119, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := coeff_lem_83 (![auxDef_13196 p K r m 0, aux_sym_3790 p (auxDef_10575 r m) K
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246,
    aux_sym_3790 p (auxDef_10575 r m) K aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389] : aux_sym_3628 p (Fin 3) (AuxStruct4 K (auxDef_10575 r m))) h0 hM
  rw [(aux_eq_lem_15158 r _ _ _).2] at h
  rw [← coeff_lem_32 (p := p) (K := K)]
  exact h

private theorem aux_lem_10328 (U : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (aux_sym_3790 p (auxDef_10575 r m) K y) := by
  simpa [auxDef_10575] using
    mem_of_finset_lem_39 (p := p) (dep := auxDef_10575 r m) (K := K) (n := m + 1) U y m

private theorem mem_of_finset_lem_99 (U : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) (y y' : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (aux_sym_3790 p (auxDef_10575 r m) K y ^ r * aux_sym_3790 p (auxDef_10575 r m) K y') :=
  ((aux_lem_10328 U y).pow r).mul (aux_lem_10328 U y')

private theorem mem_of_finset_lem_103 (U : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) (c0 c1 : ℕ)
    (h0 : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U) (c0 : ℤ) m (auxDef_13196 p K r m 0))
    (h1 : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U) (c1 : ℤ) m (auxDef_13196 p K r m 1))
    {B : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ submoduleDef_45 p _ K (aux_sym_5845 {i}) B) :
    ev K (auxDef_2553 2 (m + 1)) (auxDef_13196 p K r m) P ∈
      submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (auxDef_13196 p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h_step_50472 : ∀ a ∈ P.support, ∀ i : Fin 2, (aux_sym_8248 p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := aux_sym_6919.1 (hP i) a ha
    rw [sum_eq_lem_677, Finset.sum_eq_single i (fun b _ hb => by simp [aux_sym_5845, hb]) (by simp)] at h
    simp only [aux_sym_5845, Finset.mem_singleton_self, ↓reduceIte, one_mul, auxDef_2553] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have h_step_5932 := mem_of_alg_hom_coeff_lem_2 (Q := P) (auxDef_1737 p (auxDef_10575 r m) K (m + 1) U)
    AuxNs2270.aux_mono_lem_158 AuxNs2270.alg_hom_mem_lem_33 (z := auxDef_13196 p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have aux_sym_1305 := mul_le_mul_of_nonneg_left (h_step_50472 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (h_step_50472 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := AuxNs2270.aux_mem_lem_2684 (fun _ => le_refl _) h_step_5932
  refine aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem finsupp_eq_lem_93 (ω : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) (g : ℕ) :
    aux_sym_377 p ω (Finsupp.single (auxDef_9871 (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [AuxNs2270.finsupp_eq_lem_38, aux_sym_3308]
  simp only [auxDef_9871, auxDef_10575, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem mem_of_prime_lem_68 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ aux_sym_5976 p (aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ aux_sym_3628 : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m),
      ev (p := p) (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_13196 p (aux_sym_7932 p) r m) P =
      (auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ auxDef_9942
          r s l m * aux_sym_3628 ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)
          : ℕ) : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)
          : ℕ) : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389,
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, aux_sym_6589⟩ := aux_iff_lem_707.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := auxDef_9942 r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, auxDef_9942, aux_sym_5167.aux_sym_349.aux_sym_4230]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have aux_sym_10642 := aux_sym_6589 0 r hr1 (by nlinarith)
  have hv1 := aux_sym_6589 1 r hr1 (by nlinarith)
  rw [hg] at aux_sym_10642 hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := aux_lem_24103 aux_sym_10642 hM
  have h_step_43326 : ∀ b ∈ F.support, p ^ m * g ≤ b (auxDef_9871 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) := by
    intro b hb
    have h := aux_le_lem_3584 (aux_lem_24017 hv1 hM)
      (by rw [hF]; exact finsupp_mem_lem_7 _ _ hb)
    simpa [Finsupp.single_apply, aux_ne_lem_103] using h
  obtain ⟨aux_sym_3628, h_step_26073⟩ := AuxNs2270.of_mvpoly_lem_226 h_step_43326
  rw [h_step_26073] at hF
  have hB : ∀ (U : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) (c0 c1 : ℕ),
      aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) (aux_sym_7932 p) (m + 1) U) (c0 : ℤ) m
        (auxDef_13196 p (aux_sym_7932 p) r m 0) →
      aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) (aux_sym_7932 p) (m + 1) U) (c1 : ℤ) m
        (auxDef_13196 p (aux_sym_7932 p) r m 1) →
      ∀ b ∈ aux_sym_3628.support, aux_sym_5845 U aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * (g : ℝ) + (aux_sym_5845 U aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 * (g : ℝ) +
          aux_sym_377 p (aux_sym_5845 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := aux_sym_6919.1 (mem_of_finset_lem_103 U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact finsupp_mem_lem_7 _ _ (finsupp_mem_lem_7 _ _ hb))
    rwa [aux_lem_25787, aux_lem_25787, finsupp_eq_lem_93, finsupp_eq_lem_93] at h
  have eT : ∀ x : ℕ, ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [aux_sym_5167.aux_sym_349.aux_sym_4230, Nat.cast_mul]
  refine ⟨aux_sym_3628, by rw [hF, aux_eq_lem_2472, aux_eq_lem_2472, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine aux_sym_6919.2 fun b hb => ?_
    have h := hB {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} 1 0 ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).aux_lem_439 (by simp))
      ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).aux_lem_439 (by simp)) b hb
    have aux_sym_7635 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = 0 :=
        by simp [aux_sym_5845]
    have aux_sym_4725 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = 0 :=
        by simp [aux_sym_5845]
    rw [aux_sym_7635, aux_sym_4725] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine aux_sym_6919.2 fun b hb => ?_
    have h := hB {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} 0 1 ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).aux_lem_439 (by simp))
      ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).aux_lem_439 (by simp)) b hb
    have aux_sym_7635 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = 0 :=
        by simp [aux_sym_5845]
    have aux_sym_4725 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = 0 :=
        by simp [aux_sym_5845]
    rw [aux_sym_7635, aux_sym_4725] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine aux_sym_6919.2 fun b hb => ?_
    have h := hB {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274} r 0 ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).aux_lem_439 (by simp))
      ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).aux_lem_439 (by simp)) b hb
    have aux_sym_7635 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = 1 :=
        by simp [aux_sym_5845]
    have aux_sym_4725 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = 0 :=
        by simp [aux_sym_5845]
    rw [aux_sym_7635, aux_sym_4725, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine aux_sym_6919.2 fun b hb => ?_
    have h := hB {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246} 0 r ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).aux_lem_439 (by simp))
      ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).aux_lem_439 (by simp)) b hb
    have aux_sym_7635 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = 0 :=
        by simp [aux_sym_5845]
    have aux_sym_4725 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = 1 :=
        by simp [aux_sym_5845]
    rw [aux_sym_7635, aux_sym_4725, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine aux_sym_6919.2 fun b hb => ?_
    have h := hB {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ
        0 0 ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275).aux_lem_439 (by simp))
      ((mem_of_finset_lem_99 _ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389).aux_lem_439 (by simp)) b hb
    have aux_sym_7635 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 = 0 := by simp [aux_sym_5845]
    have aux_sym_4725 : aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 = 0 := by simp [aux_sym_5845]
    rw [aux_sym_7635, aux_sym_4725] at h
    push_cast at h
    linarith

theorem eq_of_prime_lem_77 (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (aux_sym_3628 h_step_37751 : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m))
    (h : (auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ g * aux_sym_3628 =
      (auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * auxDef_6301 p _ r m aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246) ^ g * h_step_37751) : aux_sym_3628
          = h_step_37751 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [aux_eq_lem_2472, X_ne_zero]

private theorem aux_le_lem_10681 {r : ℕ} (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    (1 : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) y ≤ aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} y + aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} y + aux_sym_5845
        {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274} y + aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246} y +
      aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ) y :=
          by
  simp only [aux_sym_5845, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem finset_le_lem_35 {r : ℕ} (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r)) y ≤ aux_sym_5845
        {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} y + aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} y := by
  simp only [aux_sym_5845, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem aux_eq_lem_15713 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p (ω₁ + ω₂) a = aux_sym_377 p ω₁ a + aux_sym_377 p ω₂ a := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem mem_of_prime_lem_42 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (aux_sym_3628 : AuxStruct4 (aux_sym_7932 p) (auxDef_10575 r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l +
        s) : ℕ) : ℝ))
    (h₂ : aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l +
        s) : ℕ) : ℝ))
    (h₃ : aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}) ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ)) 0) :
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ 1 (((r + 1) * (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)) : ℕ) : ℝ) ∧
      aux_sym_3628 ∈ submoduleDef_45 p (auxDef_10575 r m) _ (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) ((2 *
          aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) := by
  have hA : aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) + aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) + aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l
      + 2 * s * r) + aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s * r) ≤
      (r + 1) * (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m) key]
  refine ⟨aux_sym_6919.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩
  · have hm := aux_lem_31732 (p := p) aux_le_lem_10681 a
    simp only [← Pi.add_def, aux_eq_lem_15713] at hm
    have hA' : ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) + ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ)
        +
        ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) + ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [aux_sym_6919.1 h₁ a ha, aux_sym_6919.1 h₂ a ha, aux_sym_6919.1 h₃ a ha, aux_sym_6919.1 h₄ a ha,
      aux_sym_6919.1 h₅ a ha]
  · have hm := aux_lem_31732 (p := p) finset_le_lem_35 a
    simp only [← Pi.add_def, aux_eq_lem_15713] at hm
    have hA' : ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) + ((aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ)
        =
        ((2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [aux_sym_6919.1 h₁ a ha, aux_sym_6919.1 h₂ a ha]

end aux_sym_4781.AuxNs2318
