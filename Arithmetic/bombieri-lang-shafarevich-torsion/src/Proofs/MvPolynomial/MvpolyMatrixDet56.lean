import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs
import Proofs.General.AuxDefs4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace21
import Proofs.MvPolynomial.MvpolyMatrixDet50

noncomputable section

open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033 aux_sym_4033.aux_sym_7037

namespace aux_sym_7646.E

abbrev aux_sym_1601 (Γ : AuxStruct232) (Z : Γ.α → Set ℂ) : Prop := AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev aux_sym_8188 (Γ : AuxStruct232) {J V : Γ.α → Type} [∀ a, aux_decl_845 (J a)] [∀ a, aux_decl_845 (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2

def auxDef_10322 (Φ : ∀ (Γ : AuxStruct232) (J : Γ.α → Type) [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → aux_sym_123 (N a) ℂ), Prop) : Prop := auxDef_11751 fun Γ J _ _ => ∀ N G, aux_sym_4937 Γ N → aux_sym_8188 Γ G → Φ Γ J N G

def mvpolyComplexCoeffDef_10 : Prop := (auxDef_11751 fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, aux_sym_3583 Γ y → aux_sym_1601 Γ fun a => aux_sym_6188 (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, aux_sym_1601 Γ Z → aux_sym_3715 Γ q → aux_sym_4937 Γ b → (aux_sym_4950 Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (aux_sym_4950 Γ fun a => AuxStruct101 (Z a) (b a) (q a)) ∧ (aux_sym_4950 Γ fun a => (q a).IsHomogeneous (b a)) ∧ aux_sym_4950 Γ fun a => q a = 0) ∧
  (auxDef_10322 fun Γ _ _ _ _ H => ∀ Z b f, aux_sym_1601 Γ Z → aux_sym_4937 Γ b → aux_sym_3715 Γ f → aux_sym_4950 Γ fun a => auxDef_76 (Z a) (b a) (H a) (f a)) ∧
  auxDef_11751 fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → aux_sym_123 (N a) ℂ) → Prop), aux_sym_4937 Γ N → aux_sym_4937 Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → aux_sym_123 (N (σ z)) ℂ), aux_sym_328 Γ Δ σ → aux_sym_8188 Δ q → aux_sym_4950 Δ fun z => P (σ z) (q z)) →
      aux_sym_4950 Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def mvpolyMatrixDetDef_26 : Prop := (auxDef_11751 fun Γ V _ _ => (∀ i : ∀ a, V a, AuxStruct54 Γ i → aux_sym_3715 Γ fun a => X (i a)) ∧
    (∀ t, aux_sym_2464 Γ t → aux_sym_3715 Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, aux_sym_3715 Γ f → aux_sym_3715 Γ g →
      (aux_sym_3715 Γ fun a => f a + g a) ∧ (aux_sym_3715 Γ fun a => f a * g a) ∧ (aux_sym_3715 Γ fun a => f a - g a) ∧
        (∀ k, aux_sym_4937 Γ k → aux_sym_3715 Γ fun a => f a ^ k a) ∧ ∀ x, aux_sym_3583 Γ x → aux_sym_2464 Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), aux_sym_4937 Γ p → aux_sym_8188 Γ M →
      aux_sym_3715 Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, aux_decl_845 (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), aux_sym_6522 Γ J → aux_sym_8188 Γ G →
      (aux_sym_3715 Γ fun a => ∑ j, G a j) ∧ (aux_sym_3715 Γ fun a => ∏ j, G a j) ∧ (∀ f, aux_sym_3715 Γ f → aux_sym_3715 Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, aux_decl_845 (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), aux_sym_8188 Γ G' →
        aux_sym_8188 Γ fun a => Sum.elim (G a) (G' a)) ∧
  auxDef_10322 fun Γ _ _ _ _ G => (AuxStruct23 Γ fun a => {x | aux_sym_3628 (G a) x}) ∧ ∀ c, aux_sym_4937 Γ c → aux_sym_8188 Γ fun a => aux_sym_10420 (c a) (G a)

def matrixComplexDef_20 : Prop := ∀ (Γ : AuxStruct232) (s N : Γ.α → ℕ), aux_sym_4937 Γ s → aux_sym_4937 Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → aux_sym_123 (N a) ℂ, aux_sym_8188 Γ G → aux_sym_3715 Γ fun a => aux_sym_3187 (G a)) ∧ ∀ F : ∀ a, aux_sym_6570 (s a) (N a) ℂ, aux_sym_3715 Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (aux_sym_3583 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (aux_sym_3715 Γ fun a => aux_sym_6299 (g a) (F a)) ∧ aux_sym_3715 Γ fun a => mvpolyMatrixSumDef_6 (g a) (F a)) ∧
    (∀ z, aux_sym_3583 Γ z → aux_sym_3715 Γ fun a => aux_sym_2944 (F a) (z a)) ∧ aux_sym_4950 Γ fun a => ∀ Y, mvpolyMatrixSumDef_6 Y (F a) = 0 → Y = 0

def auxDef_4234 : Prop := auxDef_10322 fun Γ _ _ _ _ G => ∀ n a b e, aux_sym_4937 Γ n → aux_sym_4937 Γ a → aux_sym_4937 Γ b → aux_sym_4937 Γ e →
  aux_sym_4950 Γ fun z => mvpolyMatrixDetDef_33 (n z) (a z) (b z) (e z) (G z)

def auxDef_1380 : Prop := auxDef_10322 fun Γ _ _ _ _ G => ∀ c d e, aux_sym_4937 Γ c → aux_sym_4937 Γ d → aux_sym_4937 Γ e →
  (aux_sym_4950 Γ fun z => evalProdDef_2 (c z) (d z) (e z) (G z)) ∧ aux_sym_4950 Γ fun z => evalSumDef (d z) (e z) (G z)

def auxDef_10350 : Prop := auxDef_10322 fun Γ _ _ _ _ G => ∀ Z n a b e e', aux_sym_1601 Γ Z → aux_sym_4937 Γ n → aux_sym_4937 Γ a → aux_sym_4937 Γ b → aux_sym_4937 Γ e → aux_sym_4937 Γ e' →
  aux_sym_4950 Γ fun z => ∃ γ, sumDef_141 (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def complexDef_69 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), aux_sym_4937 Γ E →
  aux_sym_4937 Γ b → aux_sym_4937 Γ p → aux_sym_3583 Γ y → aux_sym_3583 Γ τ → aux_sym_4950 Γ fun a => optionSumDef (E a) (b a) (y a) (τ a)

def AuxNs1431 (Φ : ∀ (Γ : AuxStruct232) (_ : Γ.α → AuxStruct249) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : AuxStruct232) (D : Γ.α → AuxStruct249) (k : Γ.α → ℕ),
  (aux_sym_4937 Γ fun z => (D z).s) → (aux_sym_4937 Γ fun z => (D z).N) → (aux_sym_4937 Γ fun z => (D z).n) → (aux_sym_4937 Γ fun z => (D z).d) →
  (aux_sym_4937 Γ fun z => (D z).a) → (aux_sym_4937 Γ fun z => (D z).b) → (aux_sym_4937 Γ fun z => (D z).e) → (aux_sym_4937 Γ fun z => (D z).T) → aux_sym_4937 Γ k →
  (aux_sym_8188 Γ fun z => (D z).G) → (aux_sym_3583 Γ fun z => (D z).y) →
  (aux_sym_3583 Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def auxDef_1988 (P : AuxStruct249 → ℕ → ℕ → Prop) : Prop := AuxNs1431 fun Γ D k => ∀ E, aux_sym_4937 Γ E → aux_sym_4950 Γ fun z => P (D z) (k z) (E z)

def auxDef_11992 : Prop := AuxNs1431 fun Γ D k => aux_sym_4950 Γ fun z => (D z).AuxStruct92 (k z)

def auxDef_14254 : Prop := AuxNs1431 fun Γ D k => aux_sym_4950 Γ fun z => matrixCoeffEvalDef (aux_sym_6188 (D z).y) (k z) (D z).e (aux_sym_3187 (D z).G)

def complexDef_391 : Prop := AuxNs1431 fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), aux_sym_4937 Γ p → aux_sym_3583 Γ τ →
  aux_sym_4950 Γ fun z => AuxNs3684 (k z) (aux_sym_3187 (D z).G) (D z).y (τ z)

def AuxNs255 : Prop := ∀ P, auxDef_1988 P → AuxNs416 P → AuxNs3287 P

def auxDef_3309 : Prop := (∀ a, 0 < a → AuxNs643 a 0) ∧ auxDef_10248 ∧ aux_sym_7646.AuxNs1184 ∧ intermediateFieldEventuallyFilterDef

structure AuxStruct338 : Prop where
  fld_1204 : computableDef_20
  fld_641 : mvpolyEventuallyFilterDef_2
  sized : AuxNs302
  transfer : AuxNs228
  fld_1723 : cardDef_39
  fld_1767 : eventuallyFilterDef_9
  aux_sym_9467 : auxDef_12900
  aux_sym_4609 : mvpolyIdealDef_36
  fld_502 : numberFieldFinrankDef_54
  fld_1336 : finrankInnerProdNormDef
  fld_660 : galoisNumberFieldFinrankDef_6
  fld_2451 : numberFieldFinrankFinsetDef_7
  fld_200 : numberFieldFinrankExpDef_2

structure LogStruct8 : Prop extends AuxStruct41 where
  log : auxDef_13449
  aux_sym_2551 : complexComputableDef_2
  more : auxDef_11555
  fld_1182 : complexDef_230
  fld_1477 : complexDef_58
  fld_599 : complexDef_364
  fld_1838 : complexDef_478

structure AuxStruct97 : Prop where
  fld_1722 : AuxStruct3 → AuxStruct338 → idealRingHomAevalDef_2
  fld_825 : AuxStruct3 → AuxStruct338 → intermediateFieldAevalDef
  conductor : AuxStruct3 → AuxStruct338 → idealRingHomAevalDef_2 → intermediateFieldAevalDef → AuxNs88
  level : AuxStruct3 → AuxStruct338 → AuxNs88 → AuxNs345
  aux_sym_710 : AuxStruct3 → AuxStruct338 → auxDef_12058
  fld_473 : AuxStruct3 → AuxStruct338 → submoduleDef_90
  fld_2000 : AuxStruct3 → AuxStruct338 → auxDef_10983
  fld_2834 : AuxStruct3 → AuxStruct338 → auxDef_7465 → AuxNs345 → auxDef_12058 → submoduleDef_90 → auxDef_10983 → complexDef_376
  fld_2266 : AuxStruct3 → AuxStruct338 → idealRingHomAevalDef_2 → ringHomDef_69
  fld_2471 : AuxStruct3 → AuxStruct338 → ringHomDef_137
  fld_1970 : AuxStruct3 → AuxStruct338 → ringHomDef_79
  fld_1913 : AuxStruct3 → AuxStruct338 → ringHomEventuallyFilterDef
  fld_889 : LogStruct8 → mvpolyComplexCoeffDef_10
  fld_251 : LogStruct8 → mvpolyMatrixDetDef_26
  fld_2326 : LogStruct8 → mvpolyMatrixDetDef_26 → matrixComplexDef_20
  fld_212 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_4234
  fld_716 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_1380
  fld_856 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_4234 → auxDef_1380 → auxDef_11992
  fld_1342 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_14254
  fld_1355 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_10350
  fld_2199 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → complexDef_391
  fld_203 : LogStruct8 → complexDef_69
  search : LogStruct8 → AuxNs255
  fld_885 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_1988 detCoeffDef
  fld_1354 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_11992 → auxDef_10350 → auxDef_1988 auxDef_12402
  fld_1838 : LogStruct8 → auxDef_11992 → auxDef_14254 → complexDef_391 → auxDef_1988 complexDef_76 ∧ (complexDef_69 → auxDef_1988 complexDef_476)
  fld_1437 : AuxStruct3 → AuxStruct338 → computableDef_113
  fld_432 : AuxStruct3 → AuxStruct338 → AuxNs289 → intermediateFieldEventuallyFilterDef_2
  fld_1072 : AuxStruct3 → AuxStruct338 → ringHomDef_22
  fld_199 : AuxStruct3 → AuxStruct338 → optionSumDef_6
  fld_206 : AuxStruct3 → AuxStruct338 → numberFieldFinrankSumDef_3
  fld_185 : AuxStruct3 → AuxStruct338 → AuxNs416 detCoeffDef
  fld_665 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomEventuallyFilterDef → AuxNs416 auxDef_12402
  fld_2209 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomDef_137 → auxDef_3309 → AuxNs416 complexDef_76
  fld_1133 : AuxStruct3 → AuxStruct338 → complexDef_376 → ringHomDef_137 → intermediateFieldEventuallyFilterDef_2 → ringHomDef_22 → intermediateFieldAlgHomCoeffDef → AuxNs416 complexDef_476
  fld_465 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_21
  fld_871 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_21 → numberFieldMatrixDetDef_24
  aux_sym_7090 : AuxStruct3 → AuxStruct338 → aux_sym_6503
  fld_638 : AuxStruct3 → AuxStruct338 → ringHomDef_69 → numberFieldMatrixDetDef_24 → aux_sym_6503 → auxDef_1232
  fld_1976 : AuxStruct3 → AuxStruct338 → finrankRingHomComplexDef
  fld_1826 : AuxStruct3 → AuxStruct338 → complexDef_376 → auxDef_1232 → finrankRingHomComplexDef → numberFieldFinrankLogDef_19 → AuxNs3287 complexDef_76 → finrankDef_17
  fld_1184 : AuxStruct3 → AuxStruct338 → computableDef_113 → complexDef_376 → auxDef_1232 → finrankRingHomComplexDef → ringHomDef_22 → numberFieldFinrankLogDef_72 → AuxNs3287 complexDef_476 → finrankComputableCoeffDef
  fld_1561 : AuxStruct3 → AuxStruct338 → matrixDef_3 → detDef_21
  fld_2862 : AuxStruct3 → AuxStruct338 → submoduleDef_39 → detDef_21 → auxDef_9258
  fld_1993 : AuxStruct3 → AuxStruct338 → AuxNs3287 detCoeffDef → finrankCoeffDef_3
  fld_1974 : AuxStruct3 → AuxStruct338 → complexDef_376 → AuxNs3287 auxDef_12402 → finrankRingHomAlgHomDef_2
  fld_390 : AuxStruct3 → AuxStruct338 → ringHomDef_79 → finrankRingHomAlgHomDef_2 → numberFieldFinrankAlgHomDef_20
  aux_sym_891 : AuxStruct3 → AuxStruct338 → ringHomDef_79 → finrankRingHomAlgHomDef_2 → finrankCoeffDef
  fld_133 : AuxStruct3 → AuxStruct338 → matrixCoeffDef_3
  fld_1727 : AuxStruct3 → AuxStruct338 → finrankCoeffDef_3 → numberFieldFinrankAlgHomDef_20 → matrixCoeffDef_3 → finrankCoeffDef_5
  fld_31 : AuxStruct3 → AuxStruct338 → auxDef_9437 → idealDef_57 → finrankCoeffDef → finrankCoeffDef_4
  fld_908 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_21 → numberFieldFinrankDef_21
  fld_595 : AuxStruct3 → AuxStruct338 → computableDef_113 → matrixCoeffDef_3 → finrankCoeffDef_5 → finrankCoeffDef_4 → numberFieldFinrankDef_21 → finrankComputableCoeffDef_2
  fld_1228 : AuxStruct3 → AuxStruct338 → auxDef_9258 → finrankDef_17 → finrankCoeffDef_5 → finrankCoeffDef_2 fun b _ _ => b = 0
  fld_1779 : AuxStruct3 → AuxStruct338 → computableDef_113 → auxDef_9258 → matrixCoeffDef_3 → finrankComputableCoeffDef → finrankComputableCoeffDef_2 → finrankCoeffDef_2 fun b r σ => 0 < b ∧ r ≤ σ
  fld_358 : AuxStruct3 → AuxStruct338 → finrankIdealFinsetDef
  fld_2836 : AuxStruct3 → AuxStruct338 → finrankIdealFinsetDef → ∀ ok, (∀ b r, Monotone (ok b r)) → finrankCoeffDef_2 ok → numberFieldFinrankIdealDef_31 ok
  fld_610 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_22
  aux_sym_1114 : AuxStruct3 → AuxStruct338 → numberFieldFinrankIdealDef_22 → ((numberFieldFinrankIdealDef_31 fun b _ _ => b = 0) → AuxNs954.AuxNs219) ∧ ((numberFieldFinrankIdealDef_31 fun b r σ => 0 < b ∧ r ≤ σ) → AuxNs954.auxDef_10070)

theorem aux_lem_25117 (o : AuxStruct3) (e : AuxStruct338) (f : LogStruct8) (q : AuxStruct97) (h_step_50397 : auxDef_7465) (h_step_1777 : matrixDef_3)
    (h_step_32692 : submoduleDef_39) (h_step_5716 : auxDef_3309) (h_step_4049 : numberFieldFinrankLogDef_19) : AuxNs954.AuxNs219 :=
  have h_step_11862 := q.fld_1722 o e
  have h_step_49246 := q.fld_825 o e
  have h_step_35459 := q.conductor o e h_step_11862 h_step_49246
  have h_step_48224 := q.level o e h_step_35459
  have h_step_42772 := q.aux_sym_710 o e
  have h_step_44681 := q.fld_473 o e
  have h_step_53044 := q.fld_2000 o e
  have h_step_47996 := q.fld_2834 o e h_step_50397 h_step_48224 h_step_42772 h_step_44681 h_step_53044
  have h_step_6910 := q.fld_2266 o e h_step_11862
  have h_step_13818 := q.fld_2471 o e
  have h_step_512 := q.fld_1970 o e
  have h_step_27254 := q.fld_1913 o e
  have h_step_3411 := q.fld_889 f
  have h_step_44755 := q.fld_251 f
  have h_step_45471 := q.fld_2326 f h_step_44755
  have h_step_36909 := q.fld_212 f h_step_3411 h_step_44755
  have h_step_13348 := q.fld_716 f h_step_3411 h_step_44755
  have h_step_17331 := q.fld_856 f h_step_3411 h_step_44755 h_step_45471 h_step_36909 h_step_13348
  have h_step_12347 := q.fld_1342 f h_step_3411 h_step_44755 h_step_45471
  have h_step_20112 := q.fld_1355 f h_step_3411 h_step_44755
  have h_step_45940 := q.fld_2199 f h_step_3411 h_step_44755 h_step_45471
  have h_step_46771 := q.search f
  have h_step_56081 := q.fld_885 f h_step_3411 h_step_44755 h_step_45471
  have h_step_17446 := q.fld_1354 f h_step_3411 h_step_44755 h_step_17331 h_step_20112
  have h_step_38722 := q.fld_1838 f h_step_17331 h_step_12347 h_step_45940
  have h_step_21716 := q.fld_185 o e
  have h_step_27851 := q.fld_665 o e h_step_47996 h_step_27254
  have h_step_33102 := h_step_46771 _ h_step_56081 h_step_21716
  have h_step_47517 := h_step_46771 _ h_step_17446 h_step_27851
  have h_step_15548 := q.fld_465 o e
  have h_step_4002 := q.fld_871 o e h_step_15548
  have h_step_21132 := q.aux_sym_7090 o e
  have h_step_34833 := q.fld_638 o e h_step_6910 h_step_4002 h_step_21132
  have h_step_15437 := q.fld_1976 o e
  have h_step_43249 := q.fld_1561 o e h_step_1777
  have h_step_25478 := q.fld_2862 o e h_step_32692 h_step_43249
  have h_step_9307 := q.fld_1993 o e h_step_33102
  have h_step_37693 := q.fld_1974 o e h_step_47996 h_step_47517
  have h_step_39468 := q.fld_390 o e h_step_512 h_step_37693
  have h_step_20787 := q.fld_133 o e
  have h_step_11343 := q.fld_1727 o e h_step_9307 h_step_39468 h_step_20787
  have h_step_38874 := q.fld_358 o e
  have h_step_19388 := q.fld_2836 o e h_step_38874
  have h_step_34954 := q.fld_610 o e
  have h_step_30949 := q.aux_sym_1114 o e h_step_34954
  have h_step_46289 := q.fld_2209 o e h_step_47996 h_step_13818 h_step_5716
  have h_step_51430 := h_step_46771 _ h_step_38722.1 h_step_46289
  have h_step_19946 := q.fld_1826 o e h_step_47996 h_step_34833 h_step_15437 h_step_4049 h_step_51430
  have h_step_32414 := q.fld_1228 o e h_step_25478 h_step_19946 h_step_11343
  h_step_30949.1 (h_step_19388 _ (fun _ _ _ _ _ h => h) h_step_32414)

theorem aux_lem_25138 (o : AuxStruct3) (e : AuxStruct338) (f : LogStruct8) (q : AuxStruct97) (h_step_50397 : auxDef_7465) (h_step_1777 : matrixDef_3)
    (h_step_32692 : submoduleDef_39) (h_step_27599 : AuxNs289) (h_step_34768 : intermediateFieldAlgHomCoeffDef) (h_step_48210 : auxDef_9437) (h_step_55633 : idealDef_57)
    (h_step_32268 : numberFieldFinrankLogDef_72) : AuxNs954.auxDef_10070 :=
  have h_step_11862 := q.fld_1722 o e
  have h_step_49246 := q.fld_825 o e
  have h_step_35459 := q.conductor o e h_step_11862 h_step_49246
  have h_step_48224 := q.level o e h_step_35459
  have h_step_42772 := q.aux_sym_710 o e
  have h_step_44681 := q.fld_473 o e
  have h_step_53044 := q.fld_2000 o e
  have h_step_47996 := q.fld_2834 o e h_step_50397 h_step_48224 h_step_42772 h_step_44681 h_step_53044
  have h_step_6910 := q.fld_2266 o e h_step_11862
  have h_step_13818 := q.fld_2471 o e
  have h_step_512 := q.fld_1970 o e
  have h_step_27254 := q.fld_1913 o e
  have h_step_3411 := q.fld_889 f
  have h_step_44755 := q.fld_251 f
  have h_step_45471 := q.fld_2326 f h_step_44755
  have h_step_36909 := q.fld_212 f h_step_3411 h_step_44755
  have h_step_13348 := q.fld_716 f h_step_3411 h_step_44755
  have h_step_17331 := q.fld_856 f h_step_3411 h_step_44755 h_step_45471 h_step_36909 h_step_13348
  have h_step_12347 := q.fld_1342 f h_step_3411 h_step_44755 h_step_45471
  have h_step_20112 := q.fld_1355 f h_step_3411 h_step_44755
  have h_step_45940 := q.fld_2199 f h_step_3411 h_step_44755 h_step_45471
  have h_step_46771 := q.search f
  have h_step_56081 := q.fld_885 f h_step_3411 h_step_44755 h_step_45471
  have h_step_17446 := q.fld_1354 f h_step_3411 h_step_44755 h_step_17331 h_step_20112
  have h_step_38722 := q.fld_1838 f h_step_17331 h_step_12347 h_step_45940
  have h_step_21716 := q.fld_185 o e
  have h_step_27851 := q.fld_665 o e h_step_47996 h_step_27254
  have h_step_33102 := h_step_46771 _ h_step_56081 h_step_21716
  have h_step_47517 := h_step_46771 _ h_step_17446 h_step_27851
  have h_step_15548 := q.fld_465 o e
  have h_step_4002 := q.fld_871 o e h_step_15548
  have h_step_21132 := q.aux_sym_7090 o e
  have h_step_34833 := q.fld_638 o e h_step_6910 h_step_4002 h_step_21132
  have h_step_15437 := q.fld_1976 o e
  have h_step_43249 := q.fld_1561 o e h_step_1777
  have h_step_25478 := q.fld_2862 o e h_step_32692 h_step_43249
  have h_step_9307 := q.fld_1993 o e h_step_33102
  have h_step_37693 := q.fld_1974 o e h_step_47996 h_step_47517
  have h_step_39468 := q.fld_390 o e h_step_512 h_step_37693
  have h_step_20787 := q.fld_133 o e
  have h_step_11343 := q.fld_1727 o e h_step_9307 h_step_39468 h_step_20787
  have h_step_38874 := q.fld_358 o e
  have h_step_19388 := q.fld_2836 o e h_step_38874
  have h_step_34954 := q.fld_610 o e
  have h_step_30949 := q.aux_sym_1114 o e h_step_34954
  have h_step_22089 := q.fld_203 f
  have h_step_9123 := q.fld_1437 o e
  have h_step_1464 := q.fld_432 o e h_step_27599
  have h_step_50787 := q.fld_1072 o e
  have h_step_9768 := q.fld_1133 o e h_step_47996 h_step_13818 h_step_1464 h_step_50787 h_step_34768
  have h_step_47921 := h_step_46771 _ (h_step_38722.2 h_step_22089) h_step_9768
  have h_step_19016 := q.fld_1184 o e h_step_9123 h_step_47996 h_step_34833 h_step_15437 h_step_50787 h_step_32268 h_step_47921
  have h_step_28586 := q.aux_sym_891 o e h_step_512 h_step_37693
  have h_step_34133 := q.fld_31 o e h_step_48210 h_step_55633 h_step_28586
  have h_step_46557 := q.fld_908 o e h_step_15548
  have h_step_43037 := q.fld_595 o e h_step_9123 h_step_20787 h_step_11343 h_step_34133 h_step_46557
  have h_step_6142 := q.fld_1779 o e h_step_9123 h_step_25478 h_step_20787 h_step_19016 h_step_43037
  h_step_30949.2 (h_step_19388 _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) h_step_6142)

end aux_sym_7646.E
