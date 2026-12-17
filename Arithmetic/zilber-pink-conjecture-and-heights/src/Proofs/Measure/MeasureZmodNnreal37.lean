module
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureLogNnreal21
import Proofs.Finset.NnrealFinsetCardEq5
import Proofs.Measure.MeasurableMeasureIntegrable151

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs524.mono {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → aux_sym_1797 → ℤ} {R R' B B' e e' : ℝ} (h : w.AuxNs524 ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e') :
    w.AuxNs524 ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem AuxNs1686.AuxNs3528.mono {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → aux_sym_1797 → ℤ} {B B' e e' : ℝ} (h : w.AuxNs3528 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.AuxNs3528 ω S n a V B' e' := by
  exact AuxNs1686.AuxNs524.mono h le_rfl hB he

theorem AuxNs1686.aux_lem_6942 (w : AuxNs1686) (ω : AuxNs26) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → aux_sym_1797 → ℤ) :
    w.AuxNs3528 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (IsRat.aux_sym_256 w.aux_sym_8186).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have hz : w.aux_decl_413 P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.nnreal_eq_zero_of_zmod_lem P h7 hE.1
  rw [hz, ← aux_sym_2804, (aux_eq_lem_3563 P 0).2, aux_eq_zero_lem_2150]

private theorem of_zmod_lem_53 {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → aux_sym_1797 → ZMod m} {V : σ → aux_sym_1797 → ℤ}
    (hV : ∀ α, Loc (V α)) (g : auxDef_4947) (h : AuxNs1163 τ E fun α => aux_decl_574 g (V α)) :
    AuxNs1163 τ (fun α => aux_decl_574 g⁻¹ (E α)) V := by
  refine ⟨h.1.aux_decl_574 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ aux_sym_4713 m (aux_decl_574 g (V α)) o := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, aux_sym_5952⟩ := (hV α).aux_decl_574 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : aux_decl_574 g (V α) o = aux_decl_574 g (V α) o' :=
      aux_sym_5952 fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [aux_sym_4713, h1, h2]
  have e : (fun o => aux_decl_574 g⁻¹ (E α) o ≠ aux_sym_4713 m (V α) o) =
      aux_decl_574 g⁻¹ (fun o => E α o ≠ aux_sym_4713 m (aux_decl_574 g (V α)) o) := by
    conv_lhs => rw [← aux_sym_1069.aux_eq_lem_2021 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, aux_eq_lem_7317 g⁻¹ hA]
  exact h.2 α

theorem AuxNs1686.AuxNs3528.move {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {V : σ → aux_sym_1797 → ℤ} (hV : ∀ α, Loc (V α)) {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e) (g : auxDef_4947) :
    w.AuxNs3528 ω S n a (fun α => aux_decl_574 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨g • y, f, IsRat.g w.aux_sym_8186 hy g, hf, hs, fun P hP E hE => ?_⟩
  have h_step_42058 := of_zmod_lem_53 hV g hE
  have hm : g • w.aux_decl_413 P n (a P) (fun α => aux_decl_574 g⁻¹ (E α)) = w.aux_decl_413 P n (a P) E := by
    rw [w.eq_of_zmod_nnreal_lem_92 P (ω.aux_sym_9979 P hP) (hst.1 P hP).1 g h_step_42058.1]
    simp only [aux_sym_1069.aux_eq_lem_2021]
  rw [aux_eq_lem_8263, ← hm, _root_.dist_smul]
  exact hd P hP _ h_step_42058

theorem AuxNs1686.of_nnreal_lem_119 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → aux_sym_1797 → ZMod (q α)}
    (hX : AuxNs2909 fun o α => X α o) {B e : ℝ} (h : w.AuxNs3528 ω S n a (fun α => aux_sym_1850 (X α)) B e) :
    w.AuxNs346 ω S n a q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := AuxNs2909.conj hX hX'
  have hV : ∀ α, Loc (aux_sym_1850 (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      unfold aux_sym_1850
      rw [h']⟩
  have key := AuxNs1686.AuxNs3528.move hst hV h g
  have e : (fun α => aux_sym_1850 (X' α)) = fun α => aux_decl_574 g (aux_sym_1850 (X α)) := by
    funext α
    have hx : X' α = fun o => (aux_decl_574 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem AuxNs1686.AuxNs3528.aux_sym_89 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : AuxNs2219 ω S n a) {V : σ → aux_sym_1797 → ℤ} {B e : ℝ} (h : w.AuxNs3528 ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.AuxNs3528 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have h_step_35869 : AuxNs1163 (aux_sym_358 S) (fun α => E (eq α)) V :=
    ⟨AuxNs2909.aux_sym_89 hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.aux_decl_413 P n (a P ∘ eq.symm) E = w.aux_decl_413 P n (a P) fun α => E (eq α) := by
    rw [w.eq_of_zmod_nnreal_lem_21 P h7, w.eq_of_zmod_nnreal_lem_21 P h7]
    congr 1
    obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := (w.sys P h7).eq_zero_of_zmod_lem_25 (E := fun α o => E α o) hE.1
    have hu : ∀ α', zmodPrimeNnrealDef_6 (w.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.aux_sym_6999 _ ((hst.1 P hP).1 _))
    unfold Cone.aux_decl_413
    rw [← Finset.map_univ_equiv eq, h_step_50765.eq_of_finset_lem_98 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ h_step_35869

theorem AuxNs1686.AuxNs3528.aux_sym_226 {w : AuxNs1686} {ω : AuxNs26} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (h_step_48695 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → ℤ} {B e : ℝ} (h : w.AuxNs3528 ω S₁ n a V B e) :
    w.AuxNs3528 ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : aux_sym_358 S ≤ aux_sym_358 S₁ := by
    unfold aux_sym_358
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) h_step_48695
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 h_step_48695 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end aux_sym_9833
