import Proofs.WittVector.WittNumberFieldPlace3
import Proofs.WittVector.WittMvpolySubmodule24
import Proofs.WittVector.WittMvpolySubmodule46

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)
open Fintype (card)
open aux_sym_5167.aux_sym_10058
open aux_sym_5167.V.aux_sym_309.AuxNs6365 (auxDef_7583 aux_eq_lem_2330 aux_mem_lem_555 aux_mem_lem_1088 aux_sym_3449
  aux_mem_lem_2085)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def wittCoeffDef_10 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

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
  ∑ f, auxDef_7583 p (aux_sym_7932 p) n (.inl (.inr (j, .inl (f, c)))) * pull p (aux_sym_7932 p) n (aux_sym_3617 j f b) (R' f)

theorem witt_option_eq_of_prime_lem (aux_sym_8661 : AuxNs272.wittPrimeCoeffDef_6) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → AuxNs536 (aux_sym_7932 p) n ζ) (hR : ∀ f, R f ∈ submoduleDef_45 p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : AuxNs536 (aux_sym_7932 p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ),
      P ∈ submoduleDef_45 p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ submoduleDef_45 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ submoduleDef_45 p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p] (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (aux_sym_7932 p) _ x P = wittCoeffDef_10 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) ∧
        ev (aux_sym_7932 p) _ x Q = ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) +
          wittCoeffDef_10 p n (x (.inr (j, none))) * ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) := by
  have hpf : wittDef_12 p (aux_sym_7932 p) n := aux_sym_5167.aux_sym_10678.AuxNs2322.aux_sym_6574 p (aux_sym_7932 p) n
  choose R' hR' using fun f => aux_sym_8661 p (aux_sym_7932 p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_35694 : ∀ f b, pull p (aux_sym_7932 p) n (aux_sym_3617 (ι := ι) j f b) (R' f) ∈ submoduleDef_45 p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (aux_injective_lem_45 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact AuxNs2845.aux_mem_lem_382 (hR' f).1)
  have h_step_39682 : ∀ c b, auxDef_7151 (ι := ι) p n j c b R' ∈ submoduleDef_45 p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => aux_sym_3570 (aux_mem_lem_1088 hn _) (h_step_35694 f b)
  have h_step_8181 : ∀ f, pull p (aux_sym_7932 p) n (aux_sym_3617 (ι := ι) j f true) (R' f) ∈
      submoduleDef_45 p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (aux_injective_lem_45 j f true)).1 τ _ _ (aux_mem_lem_2085 (fun o => by
      cases o with
      | none => simpa [aux_sym_3617] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have aux_sym_1515 : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] [CharP S p]
      (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (aux_sym_7932 p) _ x (pull p (aux_sym_7932 p) n (aux_sym_3617 j f b) (R' f)) =
        wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) := by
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
      (x : aux_sym_3628 p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × auxDef_230 ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (aux_sym_7932 p) _ x (auxDef_7151 p n j c b R') = ∑ f, wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, c))))) *
        wittCoeffDef_10 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (aux_sym_7932 p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [auxDef_7151, map_sum, map_mul, aux_eq_lem_2330 hn, aux_sym_1515 S x Z hx, mul_assoc]
    rfl
  refine ⟨auxDef_7583 p (aux_sym_7932 p) n (.inl (.inr (j, .inr 1))) * auxDef_7151 p n j 2 true R',
    auxDef_7151 p n j 3 false R' + auxDef_7583 p (aux_sym_7932 p) n (.inr (j, none)) * auxDef_7151 p n j 2 true R', ?_, ?_, ?_, ?_⟩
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
