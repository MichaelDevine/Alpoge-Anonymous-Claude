import Proofs.Scheme.SchemeNumberFieldMvpoly10

set_option autoImplicit false
namespace AuxNs5269
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 aux_sym_9078.F
def auxDef_3955 (k : ℕ) : Prop := complexDef_191 k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, aux_sym_5787 l x →
  auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) ∧ dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) = aux_sym_5355 l x
structure aux_sym_4831 (k : ℕ) : Prop where
  (lb : aux_sym_1288 k) (mod : auxDef_4306 k) (aux_sym_10135 : finrankSubfieldComplexDef k) (cl : auxDef_7684 k) (aux_lem_5752 : auxDef_9456 k) (alg : auxDef_11638 k) (aux_sym_1285 : auxDef_3955 k) (aux_sym_8219 : iUnionDef_5 k) (as : complexDistDef_27 k)
  (aux_sym_1727 : complexDistDef_17 k) (h_step_52678 : auxDef_13669 k) (aux_lem_15235 : ∀ S, ringHomComplexDef_7 k S) (spec : ∀ S, schemeDef_63 k S) (aux_sym_1796 : auxDef_8021 k) (aux_sym_1389 : auxDef_11117 k) (aux_sym_7872 : finsetCardDef_58 k) (aux_sym_1032 : auxDef_1095 k)
structure aux_sym_8003 (k : ℕ) : Prop extends aux_sym_4831 k where
  (rel : subfieldComplexDef_15 k) (aux_lem_32898 : finrankDef_24 k)
def aux_sym_4146 (k : ℕ) (S : aux_sym_10109) : Prop := ∀ g, AuxNs893.AuxNs873 k g fun M => ∀ a : aux_sym_6119 g M, Nonempty (aux_sym_4940 S a)
theorem aux_sym_162 {k g M : ℕ} (l : AuxNs893.AuxNs34 k g M) : 3 ∣ M :=
  l.aux_lem_104 (by norm_num) (aux_sym_3620.aux_sym_8093 k (by omega))
end AuxNs5269
