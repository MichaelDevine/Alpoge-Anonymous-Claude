import Proofs.WittVector.WittNumberFieldPlace23
import Proofs.WittVector.WittMvpolySubmoduleMem27
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolySubmodule115

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V

section h_step_53371
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {κ S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
variable (p K) in
private def wittSubmoduleDef (n : ℕ) (r : κ → WittVector p S) (w : ℝ) : Submodule K S :=
  (submoduleDef_85 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

omit [CharP K p] in
private theorem le_of_witt_lem_3 (n : ℕ) (r : κ → WittVector p S) (w w' : ℝ) :
    wittSubmoduleDef p K n r w * wittSubmoduleDef p K n r w' ≤ wittSubmoduleDef p K n r (w + w') := by
  rw [Submodule.mul_le]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  exact ⟨P * Q, aux_mem_lem_745 hP hQ, by simp⟩

private theorem mem_of_witt_lem_2 (hL : aux_sym_280.wittPrimeDef_11) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S) :
    (1 : S) ∈ wittSubmoduleDef p K n r 0 * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) 0 := by
  rw [← mul_one (1 : S)]
  refine Submodule.mul_mem_mul ⟨1, ?_, by simp⟩ (hL p K n Unit S fun _ => u).2.1
  rw [← MvPolynomial.C_1]
  exact aux_sym_5167.aux_sym_10678.AuxNs2322.aux_mem_lem_761 1 1

private theorem mem_of_witt_lem_6 (hL : aux_sym_280.wittPrimeDef_11) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w w' : ℝ} {s t : S} (hs : s ∈ wittSubmoduleDef p K n r w * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) w)
    (ht : t ∈ wittSubmoduleDef p K n r w' * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) w') :
    s * t ∈ wittSubmoduleDef p K n r (w + w') * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) (w + w') := by
  have h := Submodule.mul_mem_mul hs ht
  rw [mul_mul_mul_comm] at h
  refine mul_le_mul' (le_of_witt_lem_3 n r w w') ?_ h
  rw [Submodule.mul_le]
  intro y hy z hz
  exact (hL p K n Unit S fun _ => u).2.2.1 w w' y z hy hz

private theorem mem_of_witt_lem_12 (hL : aux_sym_280.wittPrimeDef_11) (n : ℕ) (r : κ → WittVector p S)
    (u : WittVector p S)
    {w : ℝ} {s : S} (hs : s ∈ wittSubmoduleDef p K n r w * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) w)
    (e : ℕ) :
    s ^ e ∈ wittSubmoduleDef p K n r (e * w) * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) (e * w) := by
  induction e with
  | zero => simpa using mem_of_witt_lem_2 hL n r u
  | succ e ih =>
    rw [pow_succ]
    have h := mem_of_witt_lem_6 hL n r u ih hs
    rwa [show (e : ℝ) * w + w = ((e + 1 : ℕ) : ℝ) * w by push_cast; ring] at h

omit [CharP K p] in
private theorem witt_mvpoly_lem_15 (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {m j : ℕ}
    (hj : j ≤ m) :
    (r i * u).coeff j = MvPolynomial.eval₂Hom (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((aux_sym_3790 p (fun _ : κ => m + 1) (aux_sym_10678.AuxNs243.AuxNs536 K (m + 1) Unit) i *
        WittVector.map MvPolynomial.C (aux_sym_3790 p (fun _ : Unit => m + 1) K ())).coeff j) := by
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (aux_sym_3790 p (fun _ : κ => m + 1) (aux_sym_10678.AuxNs243.AuxNs536 K (m + 1) Unit) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    simp only [aux_sym_3790, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.eval₂Hom_X' (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
          (⟨(i, k), hk'⟩ : aux_sym_384 fun _ : κ => m + 1)).symm
  have hU : ∀ k ≤ m, u.coeff k = (WittVector.map (MvPolynomial.eval₂Hom
      (ev K (fun _ : Unit => m + 1) (fun _ => u)).toRingHom
      (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2))
      (WittVector.map MvPolynomial.C (aux_sym_3790 p (fun _ : Unit => m + 1) K ()))).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.eval₂Hom_C]
    simp only [aux_sym_3790, WittVector.coeff_mk, hk', ↓reduceDIte]
    exact (MvPolynomial.aeval_X (R := K) (fun v : aux_sym_384 (fun _ : Unit => m + 1) => u.coeff v.1.2)
      (⟨((), k), hk'⟩ : aux_sym_384 fun _ : Unit => m + 1)).symm
  rw [← WittVector.map_coeff, map_mul]
  refine aux_sym_6310.witt_coeff_iff_lem_4.1 ?_ j hj
  rw [map_mul, map_mul, aux_sym_6310.witt_coeff_iff_lem_4.2 hY, aux_sym_6310.witt_coeff_iff_lem_4.2 hU]

omit [CharP K p] in
private theorem coeff_mem_lem_28 {n : ℕ} (r : κ → WittVector p S) (u : WittVector p S) (i : κ) {j : ℕ}
    (hj : j < n) :
    (r i * u).coeff j ∈ wittSubmoduleDef p K n r ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) *
      aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have aux_sym_5944 : ∀ k < m + 1, (aux_sym_3790 p (fun _ : Unit => m + 1) K ()).coeff k ∈
      submoduleDef_45 p _ K 1 (1 * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1))) := by
    intro k hk
    simp only [aux_sym_3790, WittVector.coeff_mk, hk, ↓reduceDIte]
    refine aux_sym_6919.2 fun a ha => le_of_eq ?_
    rw [aux_iff_lem_956.1 (aux_sym_5167.aux_sym_10678.AuxNs2322.aux_mem_lem_440 (p := p) (K := K) _) a ha]
    simp only [aux_sym_3308]
    ring
  have h1 := (aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_26847 (p := p) (K := K) (dep := fun _ : Unit => m + 1)
      (κ := κ) (m + 1) m 1
    (1 * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (aux_sym_5167.aux_sym_10678.AuxNs2322.witt_mvpoly_of_coeff_lem_2 m (aux_sym_384 fun _ : κ => m + 1) 1 1 _ aux_sym_5944) j hj'
  have h2 := (aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_30316 (p := p) (K := aux_sym_10678.AuxNs243.AuxNs536 K (m + 1) Unit)
      (m + 1) m i).mul
    (aux_sym_5167.aux_sym_10678.AuxNs2322.witt_ring_hom_lem_26 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1))
      (aux_sym_3790 p (fun _ : Unit => m + 1) K ())) j hj'
  have e1 : 1 * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [aux_sym_5167.aux_sym_10678.AuxNs2322.aux_iff_lem_771, e2] at h2
  have h_step_48525 := aux_sym_5167.aux_sym_10678.AuxNs2322.coeff_iff_of_mvpoly_lem_2.1 h1
  rw [e1] at h_step_48525
  rw [witt_mvpoly_lem_15 (K := K) r u i hj', MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine Submodule.mul_mem_mul_rev ⟨MvPolynomial.monomial a 1, aux_iff_lem_956.2 fun b hb => ?_, ?_⟩
      ⟨_, h_step_48525 a, rfl⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact aux_iff_lem_956.1 h2 a ha
  · change MvPolynomial.aeval (fun v : aux_sym_384 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (MvPolynomial.monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem aux_mem_lem_2644 (hL : aux_sym_280.wittPrimeDef_11) {n : ℕ} (r : κ → WittVector p S)
    (u : WittVector p S)
    (a : aux_sym_87 fun _ : κ => n) :
    ev K (fun _ : κ => n) (fun i => r i * u) (MvPolynomial.monomial a 1) ∈
      wittSubmoduleDef p K n r (aux_sym_377 p 1 a) * aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) (aux_sym_377 p 1 a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simpa [aux_sym_377] using mem_of_witt_lem_2 hL n r u
  | single_add v e f _ _ ih =>
    rw [← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul]
    have aux_sym_6589 : ev K (fun _ : κ => n) (fun i => r i * u)
        (MvPolynomial.monomial (Finsupp.single v e) 1) =
        (r v.1.1 * u).coeff v.1.2 ^ e := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
      change MvPolynomial.aeval (fun v : aux_sym_384 (fun _ : κ => n) => (r v.1.1 * u).coeff v.1.2)
          (MvPolynomial.X v) ^ e = _
      rw [MvPolynomial.aeval_X]
    have h := mem_of_witt_lem_6 hL n r u (mem_of_witt_lem_12 hL n r u (coeff_mem_lem_28 r u v.1.1 v.2) e) ih
    rw [aux_sym_6589]
    have hd : aux_sym_377 p 1 (Finsupp.single v e + f) =
        e * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) + aux_sym_377 p 1 f := by
      simp [aux_sym_377, Finsupp.weight_single, aux_sym_3308]
    rwa [hd]

end h_step_53371

theorem aux_le_lem_467 (hL : aux_sym_280.wittPrimeDef_11) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η κ S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (r : κ → WittVector p S)
    (u : WittVector p S)
    {c : ℕ} (hu : aux_sym_280.AuxNs1362 p K n x c u) (k : ℕ) :
    submoduleDef_112 p K n k (fun i => r i * u) ≤
        submoduleDef_112 p K n k r * aux_sym_280.submoduleDef_114 p K n x ((c * k : ℕ) : ℝ) := by
  classical
  have hB : ∀ d : ℝ, d ≤ k →
      aux_sym_280.submoduleDef_114 p K n (fun _ : Unit => u) d ≤ aux_sym_280.submoduleDef_114 p K n x ((c * k : ℕ) : ℝ) := by
    intro d hd
    refine ((hL p K n Unit S fun _ => u).1 hd).trans ?_
    have h := (hL p K n η S x).2.2.2.2.2.2.2 Unit (fun _ => u) c k fun _ => hu
    simpa [Nat.cast_mul] using h
  have hA : ∀ d : ℝ, 1 ≤ d → d ≤ k → wittSubmoduleDef p K n r d ≤ submoduleDef_112 p K n k r := by
    intro d h1 h2
    refine Submodule.map_mono fun P hP => ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩
    · rw [aux_iff_lem_956.1 hP a ha]; exact h1
    · rw [aux_iff_lem_956.1 hP a ha]; exact h2
  rintro _ ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  have aux_sym_4153 := aux_iff_lem_1923.1 hP.1 a ha
  have aux_sym_2090 := aux_sym_6919.1 hP.2 a ha
  exact Submodule.smul_mem _ _ (mul_le_mul' (hA _ aux_sym_4153 aux_sym_2090) (hB _ aux_sym_2090) (aux_mem_lem_2644 hL r u a))

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_309.AuxNs6365 (auxDef_7583 aux_eq_lem_2330 aux_mem_lem_555 aux_mem_lem_1088
  aux_sym_3449 aux_mem_lem_2085)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def wittCoeffDef_10 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S :=
  w.coeff 0 ^ p ^ (n - 1)

private def aux_sym_3617 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem aux_injective_lem_45 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (aux_sym_3617 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [aux_sym_3617]

private def auxDef_7151 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → AuxNs536 (aux_sym_7932 p) n (Option ζ)) :
    AuxNs536 (aux_sym_7932 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) :=
  ∑ f, auxDef_7583 p (aux_sym_7932 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (aux_sym_7932 p) n
      (aux_sym_3617 j f b) (R' f)

theorem witt_option_eq_of_prime_lem (aux_sym_8661 : AuxNs272.wittPrimeCoeffDef_6) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → AuxNs536 (aux_sym_7932 p) n ζ) (hR : ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k)
    (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧
        τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : AuxNs536 (aux_sym_7932 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ),
      P ∈ submoduleDef_45 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ submoduleDef_45 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ submoduleDef_45 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p] (x : aux_sym_3628 p ((Option ι ⊕ μ ×
          (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
            x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (aux_sym_7932 p) _ x P = wittCoeffDef_10 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f,
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) ∧
        ev (aux_sym_7932 p) _ x Q = ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) +
          wittCoeffDef_10 p n (x (.inr (j, none))) * ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) := by
  have hpf : wittDef_12 p (aux_sym_7932 p) n := aux_sym_5167.aux_sym_10678.AuxNs2322.aux_sym_6574 p (aux_sym_7932 p) n
  choose R' hR' using fun f => aux_sym_8661 p (aux_sym_7932 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_35694 : ∀ f b, pull p (aux_sym_7932 p) n (aux_sym_3617 (ι := ι) j f b) (R' f) ∈ submoduleDef_45 p _ _ 1
      ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (aux_injective_lem_45 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' f).1)
  have h_step_39682 : ∀ c b, auxDef_7151 (ι := ι) p n j c b R' ∈ submoduleDef_45 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) :=
      fun c b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_35694 f b)
  have h_step_8181 : ∀ f, pull p (aux_sym_7932 p) n (aux_sym_3617 (ι := ι) j f true) (R' f) ∈
      submoduleDef_45 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (aux_injective_lem_45 j f true)).1 τ _ _ (aux_mem_lem_2085 (fun o => by
      cases o with
      | none => simpa [aux_sym_3617] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have aux_sym_1515 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p]
      (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (aux_sym_7932 p) _ x (pull p (aux_sym_7932 p) n (aux_sym_3617 j f b) (R' f)) =
        wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (aux_injective_lem_45 j f b)).2.2.1 S x]
    have he : x ∘ aux_sym_3617 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [aux_sym_3617]
      | some i => simp only [Function.comp_apply, aux_sym_3617, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have h_step_28025 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p]
      (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S)
      (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) =
          x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (aux_sym_7932 p) _ x (auxDef_7151 p n j c b R') = ∑ f,
          wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, c))))) *
        wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f)
            (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [auxDef_7151, map_sum, map_mul, aux_eq_lem_2330 hn, aux_sym_1515 S x Z hx, mul_assoc]
    rfl
  refine ⟨auxDef_7583 p (aux_sym_7932 p) n (.inl (.inr (j, .inr 1))) * auxDef_7151 p n j 2 true R',
    auxDef_7151 p n j 3 false R' + auxDef_7583 p (aux_sym_7932 p) n (.inr (j, none)) * auxDef_7151 p n j 2 true R', ?_,
        ?_, ?_, ?_⟩
  · refine aux_sym_3449 (aux_sym_3570 (aux_mem_lem_555 hn τ _) (Submodule.sum_mem _ fun f _ =>
      aux_sym_3570 (aux_sym_3449 (aux_mem_lem_555 hn τ _) (hτ.2 f).2.1) (h_step_8181 f))) (le_of_eq ?_)
    ring
  · exact aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 2 true)) (by push_cast; linarith)
  · exact add_mem (aux_sym_3449 (h_step_39682 3 false) (by push_cast; linarith))
      (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_39682 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := h_step_28025 S x Z hx 2 true
    have h0 := h_step_28025 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, aux_eq_lem_2330 hn, h1]
      rfl
    · rw [map_add, map_mul, aux_eq_lem_2330 hn, h1, h0]
      rfl

end aux_sym_5167.AuxNs1036

end
