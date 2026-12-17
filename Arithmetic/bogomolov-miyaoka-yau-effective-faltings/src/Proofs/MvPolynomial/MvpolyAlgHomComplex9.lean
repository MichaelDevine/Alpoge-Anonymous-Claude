import Proofs.MvPolynomial.MvpolyComplexCoeff2
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1076
open MvPolynomial AuxNs6291
open scoped Classical

abbrev aux_sym_3464 (Γ : AuxStruct121) : AuxStruct121 := Γ.aux_sym_121.aux_sym_373 fun _ => B

def auxDef_1858 (Γ : AuxStruct121) : Hom (aux_sym_3464 Γ) Γ := (Hom.auxDef_9289 Γ.aux_sym_121 _).trans (Hom.aux_decl_223 Γ)

abbrev auxDef_8203 (Γ : AuxStruct121) : AuxStruct121 := (aux_sym_3464 Γ).aux_sym_373 fun _ => Bool × B

def auxDef_3388 (Γ : AuxStruct121) : Hom (auxDef_8203 Γ) Γ := (Hom.auxDef_9289 (aux_sym_3464 Γ) _).trans (auxDef_1858 Γ)

theorem mvpoly_eq_of_complex_lem_11 (y : ℕ × ℕ → ℂ) : aux_sym_5331 0 y = MvPolynomial.C (y (0, 0)) := by simp [aux_sym_5331]

theorem aux_iff_lem_1024 {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem complex_aeval_ne_zero_lem (hR : aux_sym_96) (hP : MvpolyComplexCoeffStruct) {C0 : AuxNs3853} {n : ℕ} (hn : C0.AuxNs6552 n) {f g : C0.K} {D : ℕ}
    (hf : aux_sym_7568 ℂ f + (n + 1) ^ 2 ≤ D) (hg : aux_sym_7568 ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.aux_sym_241 D (fun w => v (true, w)) ∧ g = C0.aux_sym_241 D (fun w => v (false, w)) ∧
      aeval C0.z (aux_sym_5331 D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (aux_sym_5331 D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, aux_sym_7014⟩ := aeval_ne_zero_of_complex_lem hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, aux_sym_619⟩ := aeval_ne_zero_of_complex_lem hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, aux_sym_7014, aux_sym_619⟩

def aux_sym_7117 (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem aux_eq_lem_8724 (C0 : AuxNs3853) (i : Fin 2) :
    C0.aux_sym_241 1 (fun q => if q = (true, aux_sym_7117 i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [AuxNs3853.aux_sym_241, aux_sym_5331, Finset.sum_product, Finset.sum_range_succ, aux_sym_7117]

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (h_step_28935 : auxDef_4562) (hP : MvpolyComplexCoeffStruct) (hR : aux_sym_96)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
include hD hT hP hR

theorem of_complex_lem_332 (hC : AuxNs4528 Γ C) {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : AuxNs3301 Γ (fun _ => B) y) :
    AuxNs3672 Γ C fun π x => (C π x).aux_sym_241 (D π) (y π x) := by
  obtain ⟨n, aux_sym_5630, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((AuxNs5212.const 4).mul aux_sym_8498).mul aux_sym_5630, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    eq_of_complex_lem_901 hD hT hP (hC.pull (auxDef_1858 Γ)) (aux_sym_8498.comp (auxDef_1858 Γ).aux_sym_939) (AuxNs5212.snd AuxNs5212.id') (AuxNs3301.pull hy (auxDef_1858 Γ))
      (hD.var _)⟩

theorem aux_sym_5639 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    ∃ D : Γ.P → ℕ, AuxNs5212 D ∧ (∀ π x, aux_sym_7568 ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, aux_sym_7568 ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨aux_sym_5630, -⟩ := hC.1.choose_spec
  obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
  obtain ⟨e', h_step_16665, aux_sym_7719⟩ := hψ.1
  exact ⟨_, (aux_sym_7413.add h_step_16665).add ((aux_sym_5630.add (AuxNs5212.const 1)).pow (AuxNs5212.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((aux_sym_7719 π x).trans (Nat.le_add_left _ _)) _⟩

theorem aux_eq_lem_11448 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    AuxNs111 Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, aux_sym_8498, h_step_9062, -⟩ := aux_sym_5639 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have h_step_2097 := aux_sym_8498.comp (Hom.auxDef_9289 Γ fun _ => B).aux_sym_939
  refine AuxNs111.congr (exists_of_complex_lem_4 hD (R := fun π x v => φ π x = (C π x).aux_sym_241 (D π) v ∧ ψ π x = (C π x).aux_sym_241 (D π) v)
    (hD.and (eq_of_complex_lem_1088 hD (hφ.pull (Hom.auxDef_9289 Γ _)) h_step_2097 (hD.var _))
      (eq_of_complex_lem_1088 hD (hψ.pull (Hom.auxDef_9289 Γ _)) h_step_2097 (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, aux_sym_6589⟩ := (hR _ _ (hn π x)).2 _ _ (h_step_9062 π x)
  exact ⟨v, aux_sym_6589, h ▸ aux_sym_6589⟩

theorem alg_hom_complex_lem_2 (hC : AuxNs4528 Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : AuxNs3931 Γ a) :
    AuxNs3672 Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : AuxNs3301 Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.aux_sym_204 fun _ => B) fun p => p.2 = (true, 0, 0)) (AuxNs3931.pull ha (Hom.auxDef_240 Γ _))
      (hT.ite (hD.pure (Γ := Γ.aux_sym_204 fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact AuxNs3672.congr (of_complex_lem_332 hD hT hP hR hC (AuxNs5212.const 0) hy) fun π x => by simp [AuxNs3853.aux_sym_241, mvpoly_eq_of_complex_lem_11]

theorem aux_lem_7291 (hC : AuxNs4528 Γ C) (j : Γ.P → Fin 2) : AuxNs3672 Γ C fun π x => (C π x).z (j π) := by
  have hy : AuxNs3301 Γ (fun _ => B) fun π _ q => if q = (true, aux_sym_7117 (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.aux_sym_204 fun _ => B) fun p => p.2 = (true, aux_sym_7117 (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact AuxNs3672.congr (of_complex_lem_332 hD hT hP hR hC (AuxNs5212.const 1) hy) fun π x => (aux_eq_lem_8724 (C π x) (j π)).symm

end
end AuxNs1076
end aux_sym_5167.aux_sym_7037

