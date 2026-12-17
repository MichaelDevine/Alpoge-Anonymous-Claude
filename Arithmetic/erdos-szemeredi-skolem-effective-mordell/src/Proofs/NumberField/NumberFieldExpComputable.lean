module
public import Proofs.NumberField.NumberFieldRingHomComplexEq5
public import Proofs.NumberField.NumberFieldComplexNorm
public import Proofs.NumberField.NumberFieldPolyComplex3
public import Proofs.NumberField.NumberFieldFinrankLog27
public import Proofs.NumberField.NumberFieldExpLog2
public import Proofs.NumberField.NumberFieldLogFinset4
public import Proofs.NumberField.NumberFieldComputable3
public import Proofs.NumberField.NumberFieldFinrankLog28
public import Proofs.NumberField.NumberFieldPlaceFinrankEq31
public import Proofs.NumberField.NumberFieldPlaceMatrixLe40
public import Proofs.NumberField.NumberFieldMatrixFinrankLe15
public import Proofs.NumberField.NumberFieldPlaceLinIndepLe
public import Proofs.NumberField.NumberFieldPlaceLogLe4
public import Proofs.NumberField.NumberFieldPlaceLinIndep
public import Proofs.NumberField.NumberFieldPlaceFinrankEq25
public import Proofs.NumberField.NumberFieldFinrankLinIndepNeZero
public import Proofs.NumberField.NumberFieldMatrixFinrankLe14
public import Proofs.NumberField.NumberFieldPlaceFinsetEq
public import Proofs.Polynomial.PolyFinsetCoeff7
public import Proofs.NumberField.NumberFieldPlaceFinrank43
public import Proofs.NumberField.NumberFieldPlaceIdealLe8
public import Proofs.NumberField.NumberFieldPlaceMatrixLe28
public import Proofs.NumberField.NumberFieldPlaceFinrankLt9
public import Proofs.NumberField.NumberFieldPlaceEqZero
public import Proofs.NumberField.NumberFieldPlaceFinrankEqZero4
public import Proofs.NumberField.NumberFieldLogComputable2
public import Proofs.Polynomial.PolyComplexCoeffLe
public import Proofs.Polynomial.PolyComplexNormLe6
public import Proofs.Polynomial.PolyComplexNormLe5
public import Proofs.Computability.Computable72
public import Proofs.Computability.Computable68
public import Proofs.Computability.ComputableFinsetEq
public import Proofs.Finset.FinsetCardSum50
public import Proofs.NumberField.NumberFieldPlaceValuationEq4
public import Proofs.NumberField.NumberFieldPlacePoly26
public import Proofs.NumberField.NumberFieldPolyLog2
public import Proofs.NumberField.NumberFieldISupLe
public import Proofs.Finset.LogSqrtFinsetLe
public import Proofs.NumberField.NumberFieldFinrankFinsetEq
public import Proofs.Topology.TendstoFilterFinsetLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_9843 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) : auxDef_8820 (auxDef_7697 A) :=
  aux_lem_5400 hQ aux_lem_26263 aux_lem_6828 aux_lem_26558
    aux_lem_9650 aux_lem_30803

theorem aux_lem_7026 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) : auxDef_11375 :=
  fun n d t => ⟨_, aux_lem_9843 hQ n d t⟩

theorem aux_lem_27145 (h : computableDef_155) : computableDef := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, aux_lem_9376 A hA, aux_lem_9843 hW⟩

theorem aux_lem_30012 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) :
    auxDef_6362 (auxDef_7920 A) :=
  aux_lem_3509 hQ aux_lem_18981 aux_lem_9979 aux_lem_10761
    aux_lem_1527 aux_lem_30803

theorem aux_lem_29276 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) : auxDef_12133 :=
  fun n d t => ⟨_, aux_lem_30012 hQ n d t⟩

theorem aux_lem_21405 (h : computableDef_155) : computableDef_39 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, aux_lem_23225 A hA, aux_lem_30012 hW⟩

theorem aux_lem_26488 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) :
    auxDef_7042 (auxDef_8256 (auxDef_7697 A)) :=
  aux_lem_2187 (aux_lem_9843 hQ) aux_lem_26512 aux_lem_9422
    aux_lem_22069 aux_lem_21155 aux_lem_2701
    aux_lem_22636 aux_lem_30803

theorem aux_lem_3711 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : auxDef_3766 A) : auxDef_7905 :=
  fun k d t => ⟨_, aux_lem_26488 hQ k d t⟩

theorem aux_lem_28743 (h : computableDef_155) : computableDef_172 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, aux_lem_4191 _ (aux_lem_9376 A hA), aux_lem_26488 hW⟩

theorem aux_lem_27763 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) :
    auxDef_7604 (aux_decl_815 A) :=
  aux_lem_32580 hS aux_lem_26932 aux_lem_1290 aux_lem_22149
    aux_lem_21997

theorem aux_lem_5459 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A)
    (hU : numberFieldPlaceFinrankDef_12) (h1 : numberFieldDef_211) : auxDef_8405 (auxDef_7442 (aux_decl_815 A)) :=
  aux_lem_22842 (aux_lem_27763 hS) hU h1 aux_lem_30803
    aux_lem_21997

theorem aux_lem_24296 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A)
    (hU : numberFieldPlaceFinrankDef_12) (h1 : numberFieldDef_211) : auxDef_4506 :=
  fun n d => ⟨_, aux_lem_5459 hS hU h1 n d⟩

theorem aux_lem_12987 (h : computableDef_32) (hU : numberFieldPlaceFinrankDef_12) (h1 : numberFieldDef_211) :
    computableDef_184 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (aux_lem_22212 _ (aux_lem_18893 A hA)).1, aux_lem_5459 hW hU h1⟩

theorem aux_lem_31135 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A)
    (aux_sym_5944 : logFinsetProdDef) (h2 : logFinsetDef_2) : auxDef_11225 (auxDef_8955 (aux_decl_815 A)) :=
  aux_lem_19010 (aux_lem_27763 hS) aux_sym_5944 h2

theorem aux_lem_16186 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A)
    (aux_sym_5944 : logFinsetProdDef) (h2 : logFinsetDef_2) : auxDef_1965 :=
  fun n => ⟨_, aux_lem_31135 hS aux_sym_5944 h2 n⟩

theorem aux_lem_1402 (h : computableDef_32) (aux_sym_5944 : logFinsetProdDef) (h2 : logFinsetDef_2) :
    computableDef_158 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (aux_lem_22212 _ (aux_lem_18893 A hA)).2, aux_lem_31135 hW aux_sym_5944 h2⟩

theorem exp_lem_29 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A)
    (aux_sym_5944 : logFinsetProdDef) (h2 : logFinsetDef_2) (n t : ℕ) (hn : 2 ≤ n) :
    AuxNs3019.finsetSumProdDef_9 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (aux_decl_815 A n 1 t)) :=
  exp_lem_52 (aux_lem_27763 hS) aux_sym_5944 h2 n t hn

theorem aux_lem_18135 : auxDef_13434 := aux_lem_4281

theorem aux_lem_31923 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) :
    auxDef_13679 (auxDef_10265 (aux_decl_815 A) auxDef_4992) :=
  aux_lem_26403 (aux_lem_22537 (aux_lem_27763 hS)
      aux_lem_32187 aux_lem_3999) aux_lem_966
    aux_lem_25385 aux_lem_15498 aux_lem_16484 aux_lem_30803

theorem aux_lem_25519 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) : auxDef_7952 :=
  fun n e d => ⟨_, aux_lem_31923 hS n e d⟩

private theorem aux_eq_lem_6583 (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem computable_lem_787 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have aux_sym_5024 : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) aux_sym_5024.to₂).of_eq fun a => (aux_eq_lem_6583 (f a) (g a)).symm

theorem computable_lem_352 : Computable auxDef_4992 := by
  have aux_sym_10106 : Computable fun d : ℕ => 6 ^ d := computable_lem_787 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) aux_sym_10106) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := computable_lem_787 hb Primrec.succ.to_comp
  have hc : Computable auxDef_500 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem aux_lem_3121 (h : computableDef_32) : computableDef_64 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, aux_lem_2698 _ auxDef_4992 (aux_lem_18893 A hA) computable_lem_352,
    aux_lem_31923 hW⟩

theorem aux_lem_20951 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) :
    auxDef_14126 (auxDef_460 (aux_decl_815 A)) :=
  aux_lem_4562 (aux_lem_27763 hS) aux_lem_8541 aux_lem_30803

theorem aux_lem_14846 {A : ℕ → ℕ → ℕ → ℕ} (hS : auxDef_9189 A) : auxDef_5912 :=
  fun n d t hn => ⟨_, aux_lem_20951 hS n d t hn⟩

theorem aux_lem_9837 (h : computableDef_32) : computableDef_90 := by
  obtain ⟨A, hA, hW⟩ := h
  exact aux_lem_21175 ⟨_, aux_lem_18893 A hA, aux_lem_27763 hW⟩
    aux_lem_8541 aux_lem_30803

end aux_sym_5167.AuxNs191.AuxNs380
