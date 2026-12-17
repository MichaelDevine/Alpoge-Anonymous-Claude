import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasureZmodPrime19
import Proofs.ZMod.ZmodPrimeNnreal3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

private theorem aux_lem_21416 {x : aux_sym_6687 W j} (hx : AuxStruct273 x) : AuxStruct273 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (zmod_lem_146 (Nat.le_succ j)), fun _ hE => hx.aux_sym_3123 _ (hE.comp (zmod_lem_146 (Nat.le_succ j)))⟩

private theorem aux_eq_lem_16423 (x : aux_sym_6687 W j) : auxDef_6216 x = pre 1 x := funext fun L => by simp [auxDef_6216, pre]

private theorem aux_eq_lem_9520 (x : aux_sym_6687 W j) : (auxDef_6216 x).up (j + 1 + 1) = auxDef_6216 (x.up (j + 1)) := funext fun L => by
  have low : aux_sym_1611 p 0 ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_1611 p 0 ∘ L := funext fun ω => eq_of_zmod_lem_174 (by omega) (by omega) _
  have high : aux_sym_5456 p j ∘ aux_sym_27 p (j + 1) ∘ L = aux_sym_27 p j ∘ aux_sym_5456 p (j + 1) ∘ L :=
    funext fun ω => (aux_sym_4366.eq_of_zmod_lem_232 (Nat.le_succ j) _).symm
  simp only [aux_sym_6687.up, auxDef_6216, low, high]

theorem aux_lem_22378 (h_step_32103 : primeNnrealDef_7) (h_step_7580 : primeNnrealDef_6) : primeNnrealDef_4 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨aux_sym_8270, h_step_49106, aux_sym_8639⟩, ⟨lx, h_step_3128, lq⟩, split⟩ := h
  have one : ∀ {k} {y : aux_sym_6687 W k}, Le y (aux_sym_9505 W) → Le y fun E => (1 : ℝ≥0) • aux_sym_9505 W E := fun hy => by simpa using hy
  have h_step_8300 := h_step_7580 aux_sym_8270 (one lx)
  have h_step_39285 := h_step_7580 h_step_49106 (one h_step_3128)
  have aux_sym_8446 := h_step_7580 aux_sym_8639 lq
  have nu := aux_lem_21416 h_step_49106
  refine ⟨⟨aux_eq_lem_16423 x ▸ h_step_8300.1, aux_eq_lem_16423 x' ▸ h_step_39285.1, aux_sym_8446.1⟩, ⟨?_, ?_, aux_sym_8446.2.1⟩, ?_⟩
  · rw [aux_eq_lem_16423]
    simpa using h_step_8300.2.1
  · rw [aux_eq_lem_16423]
    simpa using h_step_39285.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂))) :=
    (aux_sym_4366.aux_lem_29502 hA ((zmod_bijective_lem_7 (j + 1)).prodMap (zmod_bijective_lem_7 (j + 1)))).comp
      (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := aux_sym_3104.1 all
  have h_step_42958 : Indep (aux_sym_352 (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂))) Z :=
    hi.mono (aux_sym_4366.aux_lem_24822 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((aux_sym_1611 p 0 a.1, aux_sym_1611 p 0 a.2), (aux_sym_5456 p (j + 1) a.1, aux_sym_5456 p (j + 1) a.2))) (aux_sym_352 A₁ A₂)) fun _ _ e => e
  have h_step_25364 := aux_lem_14674 hNB h_step_42958
  have h_step_10233 := AuxNs1721.aux_lem_28188 h_step_42958 (AuxNs1721.aux_sym_2975 _ _)
  have h_step_38930 : auxDef_10189 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have h_step_56145 : auxDef_10189 (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have h_step_37038 : ∀ (y : aux_sym_6687 W (j + 1)), AuxStruct273 y → ∀ s : ℤ,
      aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) (y (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hB s)).1).mono (aux_lem_12929 h_step_38930 h_step_56145 s)
  have h_step_37766 := (nu.eqv.aux_sym_35 (aux_sym_3104.1 hB).2.1).mono h_step_56145
  have aux_sym_10901 : ∀ v, aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (AuxNs1721.aux_sym_2975 _ _)
  have h_step_1615 : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 (aux_sym_352 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂)) Z)
      ((l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => aux_sym_459 (aux_sym_459 (of_nnreal_lem_478 (h_step_37038 x aux_sym_8270 _) l) (of_nnreal_lem_478 h_step_37766 l)) (aux_sym_10901 v)
  have label : ∀ v : Fin 3, (l • auxDef_6216 x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (auxDef_6216 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂
        ((l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [aux_eq_lem_9520, aux_eq_lem_16423, aux_eq_lem_16423, ← aux_sym_7451, h_step_32103 aux_sym_8270 (one lx) nu A₁ A₂ hA, one_smul, aux_sym_7451, aux_sym_7451]
    exact (dist_eq_lem_62 h_step_25364 ((aux_lem_13361 hN.1).smul l) (of_nnreal_lem_478 (aux_sym_9660 hN.1) l)
      (aux_sym_459 (of_nnreal_lem_478 (h_step_37038 x aux_sym_8270 _) l) (of_nnreal_lem_478 h_step_37766 l)) (aux_sym_10901 v)).2.symm
  have h_step_49228 : (nnrealDef_28 θ fun v => (l • auxDef_6216 x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • (auxDef_6216 x').up (j + 1 + 1) A₂) ⊞₂ c v) =
      R • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂ nnrealDef_28 θ fun v =>
        (l • x (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have aux_sym_5108 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [nnrealDef_28, nnreal_eq_of_zmod_lem_4 (zmod_injective_lem hp) hN h_step_25364 h_step_1615 l 6, Nat.cast_ofNat,
      eq_of_nnreal_lem_38 hN h_step_25364 (of_zmod_lem_33 (zmod_injective_lem hp) h_step_1615 6) weight, aux_sym_5108]
  have h_step_52151 : (pre R q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • (auxDef_6216 x').up (j + 1 + 1) A₂) ⊞₂ nnrealDef_28 θ c =
      R • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂
        ((q (aux_decl_292 (aux_sym_5456 p (j + 1) ∘ A₁) (aux_sym_5456 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1) (aux_sym_5456 p (j + 1) ∘ A₂)) ⊞₂ nnrealDef_28 θ c) := by
    have aux_sym_9348 : R • auxDef_6216 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [auxDef_6216, pre, aux_sym_7451]
    rw [aux_eq_lem_9520, aux_sym_9348, h_step_32103 aux_sym_8639 lq (AuxNs2796.of_nnreal_lem_113 nu R) A₁ A₂ hA 6]
    exact (dist_eq_lem_62 h_step_25364 ((aux_lem_13361 hN.1).smul R) (of_nnreal_lem_478 (aux_sym_9660 hN.1) R)
      (aux_sym_459 (h_step_37038 q aux_sym_8639 6) (of_nnreal_lem_478 h_step_37766 R)) (of_nnreal_lem_312 hp h_step_25364.2.1 aux_sym_10901 θ)).2.symm
  rw [h_step_49228, h_step_52151]
  exact (pow_le_pow_left₀ dist_nonneg (AuxNs5947.dist_lem_17 _ _ _) 2).trans (split _ _ Z c hB h_step_10233 hc)

end aux_sym_5167.E.AuxNs6906
