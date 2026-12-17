module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3840
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518
open scoped Polynomial

def AuxNs3840 : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α

def auxDef_2651 (α : ℝ) : Set (ℚ × ℚ) := {z | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1}

def auxDef_10427 (f : aux_sym_3199) (α : ℝ) : Prop :=
  0 < α ∧ Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α} (Set.range (Nat.cast : ℕ → ℚ))

def mvpolyDef_169 : Prop := ∀ (f : aux_sym_3199) (q : ℚ), 0 < q → 3 ≤ f.totalDegree → auxDef_10555 f (auxDef_2651 q) ∨ AuxNs5216 f (auxDef_2651 q)

def auxDef_12650 : Prop := auxDef_181 → AuxNs305 → mvpolyDef_169

def mvpolyDef_180 : Prop := ∀ (f : aux_sym_3199) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → aux_sym_199 f 1 f.totalDegree a = 0 →
  AuxNs3832 (auxDef_6577 1 a) (auxDef_10555 f)

def auxDef_13129 : Prop := polyAevalDef_16 → mvpolyDef_180

def AuxNs465 : Prop := ∀ (f : aux_sym_3199) (a : ℝ), 3 ≤ f.totalDegree → 0 < a → Irrational a → AuxNs3832 (auxDef_6577 1 a) (auxDef_10555 f) ∨ AuxNs397 f

def auxDef_1092 : Prop := mvpolyDef_180 → polyDef_128 → AuxNs4317 → polyDef_87 → polyDef_170 → polyDef_41 → AuxNs465

def mvpolyDef_263 : Prop := ∀ (f : aux_sym_3199) (α : ℝ), auxDef_10427 f α → 3 ≤ f.totalDegree → auxDef_10555 f (auxDef_2651 α)

def auxDef_11412 : Prop := auxDef_6153 → mvpolyDef_169 → AuxNs465 → auxDef_12494 → auxDef_9652 → auxDef_12867 → mvpolyDef_263

def polyFinsetEvalDef_3 : Prop := ∀ (f : aux_sym_3199) (α : ℝ), auxDef_10427 f α → auxDef_10555 f (auxDef_2651 α) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
  ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_2651 α ∧ val f z = n ∧
    (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def auxDef_13514 : Prop := polyFinsetCardDef_2 → polyFinsetEvalDef_3

def mvpolyDef_56 : Prop := ∀ (f : aux_sym_3199) (α : ℝ), auxDef_10427 f α → f.totalDegree ≤ 2

def auxDef_5268 : Prop := polyFinsetEvalDef_6 → mvpolyDef_263 → polyFinsetEvalDef_3 → mvpolyDef_56

def AuxNs446 : Prop := ∀ (f : aux_sym_3199) (α : ℝ), auxDef_10427 f α → f.totalDegree ≤ 2 → ∃ c p q d e g : ℚ,
  f = C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def auxDef_3646 : Prop := ∀ α p q : ℝ, 0 < α → 0 < p → 0 < p + q * α → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
  {z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.Finite ∧
    |({z : ℤ × ℤ | 0 ≤ z.2 ∧ (z.2 : ℝ) ≤ α * z.1 ∧ p * z.1 + q * z.2 ≤ R}.ncard : ℝ) -
      α * R ^ 2 / (2 * p * (p + q * α))| ≤ K * R

def AuxNs2278 : Prop := ∀ (f : aux_sym_3199) (α : ℝ), auxDef_10427 f α → f.totalDegree ≤ 2 → f.totalDegree = 2 ∧ ¬ Irrational α

def auxDef_2229 : Prop := auxDef_12494 → AuxNs446 → auxDef_3646 → AuxNs2278

def auxDef_10223 : Prop := mvpolyDef_56 → AuxNs2278 → AuxNs3840

structure AuxNs5867 : Prop where
  aux_sym_8428 : auxDef_12650
  aux_sym_5502 : auxDef_13129
  aux_sym_9550 : auxDef_1092
  aux_sym_1339 : auxDef_11412
  aux_sym_5492 : auxDef_13514
  aux_sym_6668 : auxDef_5268
  conjugate : AuxNs446
  aux_sym_673 : auxDef_3646
  aux_sym_2860 : auxDef_2229
  aux_sym_9250 : auxDef_10223

theorem AuxNs5867.top (n : AuxNs5867) (h : AuxNs4518.AuxNs5867) (J : aux_sym_1891) (K : auxDef_3550) : AuxNs3840 := by
  have c := h.aux_sym_1072 J
  have d := h.aux_sym_2851 h.aux_sym_4165
  have a := h.aux_sym_5540 h.aux_sym_4165
  have g := h.aux_sym_10241 c h.aux_sym_10739 h.aux_sym_4962 d
  have aux_sym_4919 := h.aux_sym_6880 c h.aux_sym_10739 d h.aux_sym_1330
  have aux_sym_3644 := h.aux_sym_3796 c h.aux_sym_10739 h.aux_sym_1330 (h.aux_sym_4941 c) h.aux_sym_5714
  have t := h.aux_sym_1788 h.aux_sym_10590 h.transport h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6625 g
    (h.aux_sym_6626 c h.aux_sym_10739 h.aux_sym_4962 d h.aux_sym_4767 h.aux_sym_9108) aux_sym_4919 h.aux_sym_9655 aux_sym_3644 h.aux_sym_7361
  have s := h.aux_sym_817 h.aux_sym_10590 h.transport (h.aux_sym_10443 h.aux_sym_4165) t
    (h.aux_sym_563 h.aux_sym_10590 h.transport h.aux_sym_9961) h.aux_sym_10929 h.aux_sym_6192 h.aux_sym_6122
  have m := h.aux_sym_8357 h.aux_sym_10590 a h.aux_sym_1182 h.transport s
    (h.aux_sym_1235 h.aux_sym_10590 (h.aux_sym_5856 a) h.aux_sym_1182 h.aux_sym_2817 s)
  have o := (h.aux_sym_10203 h.transport).1
  exact n.aux_sym_9250 (n.aux_sym_6668 h.aux_sym_10734 (n.aux_sym_1339 h.aux_sym_10590 (n.aux_sym_8428 h.transport m)
    (n.aux_sym_9550 (n.aux_sym_5502 h.aux_sym_4165) h.aux_sym_6625 g aux_sym_4919 h.aux_sym_9655 aux_sym_3644) o
    (h.aux_sym_9476 h.aux_sym_4962 h.aux_sym_10690 (h.aux_sym_494 h.aux_sym_2957)) h.aux_sym_3271)
    (n.aux_sym_5492 (h.aux_sym_4463 K h.aux_sym_4962 h.parameter h.aux_sym_9341)))
    (n.aux_sym_2860 o n.conjugate n.aux_sym_673)

end aux_sym_5167.AuxNs288.AuxNs3840
