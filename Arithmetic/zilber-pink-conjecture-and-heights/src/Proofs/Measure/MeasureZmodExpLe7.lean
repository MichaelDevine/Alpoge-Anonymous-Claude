module
public import Proofs.Finset.ExpLogNnreal12
public import Proofs.ZMod.ZmodFinset2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4789
open aux_sym_4249 aux_sym_4249.aux_sym_1256 AuxNs1641

variable (L : AuxNs1641)
theorem aux_le_lem_3312 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem aux_lem_25105 (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem of_zmod_lem_268 {m : ℕ} [NeZero m] {Y : aux_sym_1797 → ZMod m} (h : AuxNs2909 Y) : Loc (aux_sym_1850 Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem aux_lem_24203 {Γ : Type} {m : ℕ} {V : aux_sym_1797 → ℤ} {Z : aux_sym_1797 → Γ} (h : auxDef_10189 V Z) : auxDef_10189 (aux_sym_4713 m V) Z :=
  fun ω ω' e => by simp only [aux_sym_4713, h ω ω' e]

theorem aux_lem_11174 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : aux_sym_1797 → ℤ} (hV : AuxNs2909 (aux_sym_4713 m V)) :
    AuxNs2909 (aux_sym_4713 m' V) := by
  subst h
  exact hV

theorem aux_eq_lem_8998 {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : aux_sym_1797 → ℤ} (hV : aux_sym_1850 (aux_sym_4713 m V) = V) :
    aux_sym_1850 (aux_sym_4713 m' V) = V := by
  subst h
  exact hV

abbrev AuxNs4832 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def aux_sym_117 (ω : aux_sym_1797) : (AuxNs4832 L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.aux_sym_491 j ω, L.aux_sym_1100 j ω))

abbrev auxDef_7395 (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev auxDef_12692 (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : aux_sym_1797) : (auxDef_7395 L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : aux_sym_1797) : (auxDef_12692 L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (AuxNs4832 L) →+ ZMod (L.aux_sym_10933 k) × (auxDef_7395 L) k × (auxDef_12692 L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aux_surjective_lem_65 (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, aux_sym_1305, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then aux_sym_1305 ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have aux_sym_8036 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne aux_sym_8036, a.2]
  · funext a
    have aux_sym_8036 : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne aux_sym_8036, h2, a.2]

theorem aux_lem_2022 (k : ℕ) (hk : k < L.n) :
    AuxNs2909 (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.aux_sym_4795.comp (aux_lem_30302 ((proj L) k hk) ((aux_surjective_lem_65 L) k hk))

theorem aux_lem_26675 {a : ℕ} (ha : a < L.n) : AuxNs2909 (L.X a) := by
  let f : (AuxNs4832 L) →+ ZMod (L.aux_sym_10933 a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.aux_sym_4795.comp (aux_lem_30302 f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem aux_lem_23949 : AuxNs2909 L.R := by
  let f : (AuxNs4832 L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.aux_sym_4795.comp (aux_lem_30302 f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem exp_le_lem_208 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have aux_sym_5417 : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have aux_sym_7719 : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem card_le_lem_41 (k : ℕ) :
    Fintype.card ((auxDef_7395 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem card_le_lem_271 (k : ℕ) :
    Fintype.card ((auxDef_12692 L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def aux_sym_204 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem aux_ne_lem_58 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((aux_sym_204 L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [aux_sym_204, Sum.elim_inl]; omega
  · simp only [aux_sym_204, Sum.elim_inr]; omega

theorem aux_injective_lem_171 (k : ℕ) (hk : k < L.n) : Function.Injective ((aux_sym_204 L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [aux_sym_204, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem zmod_le_lem_16 (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, aux_sym_1797 → ZMod (Q β)) (hyb : ℕ → aux_sym_1797 → ℤ) (hU : ∀ β, aux_sym_1850 (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : aux_sym_1797 → Fin (L.n + 1) → ZMod m) (hE : AuxNs2909 E) {r : ℝ}
    (hpr : aux_sym_297 (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ aux_sym_4713 m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → aux_sym_1797 → ZMod m, AuxNs2909 (fun ω β => E' β ω) ∧
      ∀ β, aux_sym_297 (fun ω => E' β ω ≠ aux_sym_4713 _ (aux_sym_1850 (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((aux_sym_204 L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (aux_sym_204 L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (aux_lem_30302 f ((aux_injective_lem_171 L) k hk).surjective_comp_right)
  · refine le_trans (aux_le_lem_3312 fun ω h => ⟨(aux_sym_204 L) k hk β, (aux_ne_lem_58 L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def auxDef_6721 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.aux_sym_10933 a) (fun b => L.M (k + 1 + b))

def auxDef_832 (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → aux_sym_1797 → ZMod ((auxDef_6721 L) k β)
  | .inl a => L.X a
  | .inr b => aux_sym_4713 _ (L.aux_sym_7269 (k + 1 + b))

theorem aux_lem_30943 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((auxDef_6721 L) k β) := by
  rcases β with a | b
  · exact (aux_lem_25105 L) _
  · exact (aux_lem_25105 L) _

theorem aux_eq_lem_15629 (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    aux_sym_1850 ((auxDef_832 L) k β) = L.auxDef_4538 k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.auxDef_4538 k (k + 1 + b) = L.aux_sym_7269 (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [auxDef_832, Sum.elim_inr, e]
    exact L.aux_eq_lem_1288 (by omega)

def auxDef_11316 (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.aux_sym_10933 a) (fun b => if k + 1 + b < L.n then L.aux_sym_10933 (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def auxDef_13575 (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → aux_sym_1797 → ZMod ((auxDef_11316 L) k β)
  | .inl a => L.X a
  | .inr b => aux_sym_4713 _ (L.auxDef_2327 c k (k + 1 + b))

theorem aux_lem_7779 (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((auxDef_11316 L) k β) := by
  rcases β with a | b
  · exact (aux_lem_25105 L) _
  · simp only [auxDef_11316, Sum.elim_inr]
    split_ifs
    · exact (aux_lem_25105 L) _
    · exact (aux_lem_25105 L) _

theorem aux_eq_lem_8994 : aux_sym_4713 ((L.q₀ : ℕ) ^ L.b₁) (aux_sym_1850 L.R) = L.R := by
  funext ω
  simp [aux_sym_4713, aux_sym_1850]

theorem aux_eq_lem_15391 {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    aux_sym_1850 ((auxDef_13575 L) c k β) = L.auxDef_2327 c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (aux_lem_7779 L) k (.inr b)
    simp only [auxDef_13575, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.auxDef_2327 c k (k + 1 + (b : ℕ)) = L.small (L.aux_sym_6888 c) (k + 1 + b) := by
        simp only [auxDef_2327]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact aux_eq_lem_8998 (by simp [auxDef_11316, h]) (L.aux_eq_lem_9434 hc h)
    · have e : L.auxDef_2327 c k (k + 1 + (b : ℕ)) = aux_sym_1850 L.R := by
        simp only [auxDef_2327]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine aux_eq_lem_8998 (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [auxDef_11316, h]) ?_
      rw [(aux_eq_lem_8994 L)]


theorem aux_eq_lem_15553 (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.auxDef_2327 c k j = L.small (L.aux_sym_6888 c) j := by
  simp only [auxDef_2327]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem aux_eq_lem_8045 (c : ℤ) {k : ℕ} (hk : k < L.n) : L.auxDef_2327 c k L.n = aux_sym_1850 L.R := by
  unfold auxDef_2327
  simp [show ¬ (L.n < k) by omega]

theorem aux_le_lem_8185 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.fld_2973 (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem exp_le_lem_3 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.aux_sym_7128.trans ?_, (exp_le_lem_208 L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem aux_le_lem_10231 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Lp : ℕ} {t : AuxStruct14 g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.AuxNs1035 c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have aux_sym_1386 : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ aux_sym_1386 (by have := L.fld_2715; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.aux_sym_1041 P hP
  have hu := hF.fld_1346
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end AuxNs4789
end aux_sym_9833
