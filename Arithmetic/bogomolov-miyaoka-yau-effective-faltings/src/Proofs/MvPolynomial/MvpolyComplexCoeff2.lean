import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank22
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1076
open MvPolynomial AuxNs6291
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def auxDef_2352 (Γ : AuxStruct121) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.aux_sym_204 W) (Γ.aux_sym_204 W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, AuxNs5212.aux_lem_20965 AuxNs5212.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem of_complex_lem_857 {Γ : AuxStruct121} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : AuxNs3301 Γ W' a)
    (f : ∀ π, W π → W' π) : AuxNs3301 Γ W fun π x w => a π x (f π w) := AuxNs3931.pull h (auxDef_2352 Γ f)

theorem of_complex_lem_59 (hD : MvpolyComplexAevalStruct) {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) : AuxNs111 Γ fun π x => ∀ a, R π x a :=
  hD.complex_fld_5 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.aux_sym_373 W)) ha

theorem exists_of_complex_lem_4 (hD : MvpolyComplexAevalStruct) {Γ : AuxStruct121} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : AuxNs111 (Γ.aux_sym_373 W) fun π x => R π x.1 x.2) : AuxNs111 Γ fun π x => ∃ a, R π x a :=
  hD.complex_fld_20 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.aux_sym_373 W)) ha

abbrev AuxNs189 (Γ : AuxStruct121) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  AuxNs3931 (Γ.aux_sym_373 fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : AuxStruct121}

theorem of_complex_lem_286 (hD : MvpolyComplexAevalStruct) (hP : MvpolyComplexCoeffStruct) {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : AuxNs3301 Γ (fun _ => ℕ × ℕ) y) : AuxNs189 Γ fun π x => aux_sym_5331 (D π) (y π x) :=
  hP.aux_sym_8752 (Γ := Γ.aux_sym_373 fun _ => Fin 2) aux_sym_8498 (AuxNs3301.pull hy (Hom.auxDef_9289 Γ _)) (hD.var _)

theorem of_complex_lem_503 (hD : MvpolyComplexAevalStruct) (hP : MvpolyComplexCoeffStruct) {D : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : AuxNs3301 Γ (fun _ => B) y) (b : Bool) : AuxNs189 Γ fun π x => aux_sym_5331 (D π) fun m => y π x (b, m) :=
  of_complex_lem_286 hD hP aux_sym_8498 (of_complex_lem_857 hy fun _ m => (b, m))

theorem aux_lem_28326 (hT : MvpolyMatrixDetStruct2) {p q} (hp : AuxNs189 Γ p) (hq : AuxNs189 Γ q) : AuxNs189 Γ fun π x => p π x * q π x :=
  AuxNs3931.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem aux_lem_27880 (hT : MvpolyMatrixDetStruct2) {p q} (hp : AuxNs189 Γ p) (hq : AuxNs189 Γ q) : AuxNs189 Γ fun π x => p π x + q π x :=
  AuxNs3931.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem aux_lem_9310 (hT : MvpolyMatrixDetStruct2) {p q} (hp : AuxNs189 Γ p) (hq : AuxNs189 Γ q) : AuxNs189 Γ fun π x => p π x - q π x :=
  AuxNs3931.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem complex_aux_6 {a : ∀ π, Γ.X π → ℂ} (ha : AuxNs3931 Γ a) : AuxNs189 Γ fun π x => MvPolynomial.C (a π x) :=
  AuxNs3931.congr (AuxNs3931.pull ha (Hom.auxDef_9289 Γ _)) fun _ _ => eval_C _

theorem aeval_eq_zero_lem_27 (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hP : MvpolyComplexCoeffStruct) {C : ∀ π, Γ.X π → AuxNs3853} (hC : AuxNs4528 Γ C) {p}
    (hp : AuxNs189 Γ p) : AuxNs111 Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  AuxNs111.congr (of_complex_lem_59 hD (R := fun π x a => (C π x).aux_sym_7508 a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem aux_iff_lem_312 {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem aeval_lem_7 (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hP : MvpolyComplexCoeffStruct) {C : ∀ π, Γ.X π → AuxNs3853} (hC : AuxNs4528 Γ C)
    {p q p' q'} (hp : AuxNs189 Γ p) (hq : AuxNs189 Γ q) (hp' : AuxNs189 Γ p') (hq' : AuxNs189 Γ q') :
    AuxNs111 Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : AuxNs189 Γ r) => aeval_eq_zero_lem_27 hD hT hP hC hr
  refine AuxNs111.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (aux_lem_9310 hT (aux_lem_28326 hT hp hq') (aux_lem_28326 hT hp' hq))))))))
    fun π x => ?_
  rw [aux_iff_lem_312]
  simp only [map_sub, map_mul, ne_eq]

theorem eq_of_complex_lem_901 (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (hP : MvpolyComplexCoeffStruct) {C : ∀ π, Γ.X π → AuxNs3853} (hC : AuxNs4528 Γ C)
    {D D' : Γ.P → ℕ} (aux_sym_8498 : AuxNs5212 D) (h_step_2097 : AuxNs5212 D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : AuxNs3301 Γ (fun _ => B) y)
    (hy' : AuxNs3301 Γ (fun _ => B) y') : AuxNs111 Γ fun π x => (C π x).aux_sym_241 (D π) (y π x) = (C π x).aux_sym_241 (D' π) (y' π x) :=
  aeval_lem_7 hD hT hP hC (of_complex_lem_503 hD hP aux_sym_8498 hy true) (of_complex_lem_503 hD hP aux_sym_8498 hy false) (of_complex_lem_503 hD hP h_step_2097 hy' true)
    (of_complex_lem_503 hD hP h_step_2097 hy' false)

theorem eq_of_complex_lem_1088 (hD : MvpolyComplexAevalStruct) {C : ∀ π, Γ.X π → AuxNs3853} {φ : ∀ π x, (C π x).K} (h : AuxNs3672 Γ C φ) {D : Γ.P → ℕ}
    (aux_sym_8498 : AuxNs5212 D) {y : ∀ π, Γ.X π → B → ℂ} (hy : AuxNs3301 Γ (fun _ => B) y) :
    AuxNs111 Γ fun π x => φ π x = (C π x).aux_sym_241 (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).aux_sym_241 (D π) v) (h.2.pull (((Hom.aux_sym_169 Γ).aux_decl_85 aux_sym_8498).aux_sym_373 _)) hy

end

theorem aux_eq_zero_lem_1991 (D : ℕ) : aux_sym_5331 D (fun _ => 0) = 0 := by simp [aux_sym_5331]

theorem aeval_ne_zero_of_complex_lem (hR : aux_sym_96) (hP : MvpolyComplexCoeffStruct) (C : AuxNs3853) (n : ℕ) (hn : C.AuxNs6552 n) (f : C.K) (D : ℕ)
    (hD : aux_sym_7568 ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.aux_sym_241 D y ∧ aeval C.z (aux_sym_5331 D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : aux_sym_5331 D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.aux_sym_1139 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, AuxNs3853.aux_sym_241, h1, aux_eq_zero_lem_1991, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, AuxNs3853.aux_sym_241, h0, div_zero]

end AuxNs1076
end aux_sym_5167.aux_sym_7037

