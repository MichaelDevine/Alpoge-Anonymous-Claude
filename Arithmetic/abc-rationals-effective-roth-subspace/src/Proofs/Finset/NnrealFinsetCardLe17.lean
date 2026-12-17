import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Metric.DistExpLog3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def auxDef_13106 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : auxDef_689 K dep → ℤ) :
    auxDef_689 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (aux_decl_713 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def auxDef_3626 (u : ℤ) (β : aux_sym_788 dep) (i : ℕ) (v : auxDef_689 K dep → ℤ) :
    auxDef_689 K dep → ℤ :=
  Function.update v (aux_decl_713 K dep β (i + 1)) (v (aux_decl_713 K dep β (i + 1)) + u * v (aux_decl_713 K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_2355 (u : ℤ) : auxDef_13106 K dep u 0 = id := by
  funext v x
  cases x <;> simp [auxDef_13106]

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_6436 (u : ℤ) :
    auxDef_13106 K dep u (fun β => auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) = aux_sym_1233 K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_15801 (β : aux_sym_788 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    aux_decl_713 K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  aux_eq_lem_12248 (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem finset_sum_mem_lem_13 (u : ℤ) (c : aux_sym_788 dep → ℕ) (v : auxDef_689 K dep → ℤ)
    (β : aux_sym_788 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    auxDef_13106 K dep u c v (aux_decl_713 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (aux_decl_713 K dep β k) := by
  cases i with
  | zero => simp [auxDef_13106, aux_decl_713]
  | succ j =>
    rw [aux_eq_lem_15801 β (by omega)]
    simp [auxDef_13106, hi]

omit [Fintype ι] in
private theorem aux_lem_32338 (u : ℤ) (c : aux_sym_788 dep → ℕ) (β : aux_sym_788 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    auxDef_13106 K dep u (c + Pi.single β 1) =
      auxDef_3626 K dep u β (c β) ∘ auxDef_13106 K dep u c := by
  funext v x
  have hr := aux_eq_lem_15801 (K := K) β hc
  simp only [Function.comp_apply, auxDef_3626]
  by_cases hx : x = aux_decl_713 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, finset_sum_mem_lem_13 u c v β le_rfl hc.le, hr]
    simp only [auxDef_13106, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have h_step_28198 : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : aux_sym_788 dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have aux_sym_8036 : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [auxDef_13106, h_step_28198]
    · rfl

private theorem sum_le_lem_219 (hs : NnrealCardStruct K dep τ) {q : Nat.Primes}
    {Z : auxDef_689 K dep → auxDef_3536} {pt : A.X q} {u : ℤ} {p δ : ℝ} (aux_sym_5944 : ∀ α, Loc (Z α))
    (aux_sym_5024 : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) →
      AuxNs1235 Z pt (auxDef_3626 K dep u β i) p δ) (N : ℕ) :
    ∀ c : aux_sym_788 dep → ℕ, (∀ β, c β ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) → ∑ β, c β = N →
      AuxNs1235 Z pt (auxDef_13106 K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [aux_eq_lem_2355] using aux_lem_19139
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! aux_sym_3246
      simp [aux_sym_3246] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_step_24555 : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have h_step_407 : ∀ β', c₀ β' ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (aux_le_lem_6698 hs (G.aux_sym_788.aux_sym_73 β)).2.1
      omega
    have h_step_27897 := (ih c₀ h_step_407 h_step_24555).comp aux_sym_5944 (aux_sym_5024 β (c₀ β) htop)
    rw [← aux_lem_32338 u c₀ β hQ, ← hsplit] at h_step_27897
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem aux_lem_21611 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {q : Nat.Primes}
    {Z : auxDef_689 K dep → auxDef_3536} {pt : A.X q} {u : ℤ} {p δ : ℝ} (aux_sym_5944 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (aux_sym_5024 : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) → AuxNs1235 Z pt
      (fun v => Function.update v (aux_decl_713 K dep β (i + 1))
        (v (aux_decl_713 K dep β (i + 1)) + u * v (aux_decl_713 K dep β i))) p δ) :
    AuxNs1235 Z pt (aux_sym_1233 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : aux_sym_788 dep, auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) ≤ K.Q ^ 15 :=
    calc ∑ β : aux_sym_788 dep, auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) ≤ ∑ _β : aux_sym_788 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (aux_le_lem_6698 hs _).2.1
      _ = Fintype.card (auxDef_7075 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (card_le_lem_233 h hs).2.1
  have hN' : ((∑ β : aux_sym_788 dep, auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_step_27897 := sum_le_lem_219 hs aux_sym_5944 aux_sym_5024 _ _ (fun _ => le_rfl) rfl
  rw [aux_eq_lem_6436] at h_step_27897
  exact h_step_27897.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end aux_sym_4781.AuxStruct286
