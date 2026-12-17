import Proofs.General.AuxLemmas610
import Proofs.MvPolynomial.MvpolySubmoduleIdeal13

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k K) in
abbrev derivationDef_118 : Type := Derivation k K K × K

def auxDef_1229 (w : derivationDef_118 k K) (y : K) : K := w.1 y + w.2 * y

def subringDef_35 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b)) :
    Subring K where
  carrier := Y.aux_sym_5398 b q
  mul_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := add_mem (mul_mem s₂.2 h₁) (mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  neg_mem' := by
    rintro w ⟨s, hs, h⟩
    exact ⟨s, hs, by simpa using neg_mem h⟩

def mvpolyAevalDef_106 {s : ℕ} (Y₀ : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (l : Fin s) : K :=
  aeval Y₀.x (g l) / Y₀.x b₀ ^ d

def mvpolySubmoduleDef_6 {s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) : Submodule (Y.aux_sym_7565 b) K :=
  Submodule.span (Y.aux_sym_7565 b) (Set.range (mvpolyAevalDef_106 Y₀ g d b₀))

def aux_sym_8051 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) (J : Submodule (Y.aux_sym_7565 b) K) :
    Submodule (Y.aux_sym_7565 b) (derivationDef_118 k K) where
  carrier := {w | (∀ a ∈ Y.aux_sym_7565 b, w.1 a ∈ Y.aux_sym_7565 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
    w.2 + w.1 (Y.x b) / Y.x b ∈ Y.aux_sym_7565 b}
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, j₁, e₁⟩ ⟨h₂, j₂, e₂⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · simpa using add_mem (h₁ a ha) (h₂ a ha)
    · simpa using J.add_mem (j₁ h hh) (j₂ h hh)
    · have := add_mem e₁ e₂
      convert this using 1
      simp only [Prod.snd_add, Prod.fst_add, Derivation.add_apply]
      ring
  zero_mem' := ⟨fun a _ => by simp, fun h _ => by simp, by simp⟩
  smul_mem' := by
    rintro r w ⟨h₁, j₁, e₁⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · change (r : K) * w.1 a ∈ Y.aux_sym_7565 b
      exact mul_mem r.2 (h₁ a ha)
    · exact J.smul_mem r (j₁ h hh)
    · have := mul_mem r.2 e₁
      convert this using 1
      change (r : K) * w.2 + (r : K) * w.1 (Y.x b) / Y.x b = _
      ring

def aux_decl_939 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) (N : Submodule (Y.aux_sym_7565 b) (derivationDef_118 k K)) :
    Submodule (Y.aux_sym_7565 b) (Module.Dual K (derivationDef_118 k K)) where
  carrier := {ω | ∀ w ∈ N, ω w ∈ Y.aux_sym_7565 b}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ w hw
    simpa using add_mem (h₁ w hw) (h₂ w hw)
  zero_mem' := fun w _ => by simp
  smul_mem' := by
    intro r ω h w hw
    change (r : K) * ω w ∈ Y.aux_sym_7565 b
    exact mul_mem r.2 (h w hw)

def kaehlerMvpolyFinsetDef {n s : ℕ} (Y₀ Y : AuxNs400 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.aux_sym_7565 b)) (z : Fin n → K)
    (a : Fin n → ℕ) (l : Fin s) : Prop :=
  (∀ i, z i ∈ Y.aux_sym_5398 b q ∧ z i ≠ 0 ∧
      ∀ w ∈ Y.aux_sym_5398 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.aux_sym_5398 b q →
        w / z i ∈ Y.aux_sym_5398 b q) ∧
    (∀ w ∈ Y.aux_sym_5398 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.aux_sym_5398 b q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
    aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.aux_sym_5398 b q ∧
      ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.aux_sym_5398 b q

theorem AuxNs1154.local {n s d : ℕ} {Y₀ Y : AuxNs400 k K}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} (h : AuxNs1154 Y₀ Y g d n) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.aux_sym_7565 b) ∧
      ∃ b₀, Y₀.aux_sym_7565 b₀ ≤ Y.aux_sym_7565 b ∧ ∀ q : PrimeSpectrum (Y.aux_sym_7565 b), q.asIdeal.IsMaximal →
        ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), kaehlerMvpolyFinsetDef Y₀ Y g d b₀ b q z a l :=
  h b

theorem aux_mem_lem_524 (Y : AuxNs400 k K) (b : Fin (Y.M + 1))
    (q : PrimeSpectrum (Y.aux_sym_7565 b)) {w : K} (hw : w ∈ Y.aux_sym_7565 b) : w ∈ Y.aux_sym_5398 b q :=
  ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simpa using hw⟩

theorem aux_mem_lem_2352 (Y : AuxNs400 k K) (b i : Fin (Y.M + 1)) : Y.x i / Y.x b ∈ Y.aux_sym_7565 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem aeval_mem_of_mvpoly_lem_27 (Y : AuxNs400 k K) (b : Fin (Y.M + 1))
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval Y.x F / Y.x b ^ e ∈ Y.aux_sym_7565 b := by
  have h := AuxNs4058.aeval_eq_of_mvpoly_lem_114 hF (Y.x b)⁻¹ Y.x
  have hx : (Y.x b)⁻¹ • Y.x = fun i => Y.x i / Y.x b := by
    funext i
    simp [div_eq_inv_mul]
  rw [hx, inv_pow, ← div_eq_inv_mul] at h
  rw [← h, AuxNs400.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩

theorem mem_of_mvpoly_lem_109 {s : ℕ} {Y₀ Y : AuxNs400 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {d : ℕ}
    (hg : ∀ l, (g l).IsHomogeneous d) {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    (hb : Y₀.aux_sym_7565 b₀ ≤ Y.aux_sym_7565 b) (l : Fin s) : mvpolyAevalDef_106 Y₀ g d b₀ l ∈ Y.aux_sym_7565 b :=
  hb (aeval_mem_of_mvpoly_lem_27 Y₀ b₀ (hg l))

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
