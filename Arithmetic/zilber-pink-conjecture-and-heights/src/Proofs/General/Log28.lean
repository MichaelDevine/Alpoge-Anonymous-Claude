import Proofs.NumberField.NumberFieldPadicMvpolyLe2
import Proofs.Polynomial.PolyMatrixDetLe21
import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicLe4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe7
import Proofs.Polynomial.PolyMatrixDetLe18
import Proofs.General.AuxLemmas1586
import Proofs.General.AuxLemmas1466

set_option autoImplicit false
namespace aux_sym_4729.AuxNs4961
open aux_sym_6671 aux_sym_3065 aux_sym_2639
theorem aux_lem_2975 : auxDef_5760 := fun lv aux_sym_10256 aux_sym_5655 _ _ _ _ p r aux_sym_4847 S x rk ty => by
  have ne := aux_sym_7725.aux_lem_3026
  have h_step_21356 := aux_lem_23824; have aux_sym_10565 := B.aux_sym_10565; have aux_sym_7536 := B.aux_sym_7536; have aux_sym_4826 := aux_lem_11857; have mk := aux_lem_22687; have h_step_52353 := aux_lem_22806
  have := aux_lem_31156; have := aux_sym_3065.A.aux_lem_14541; have := aux_sym_3065.A.aux_sym_2297; have := aux_sym_3065.A.aux_sym_7138; have := aux_sym_3065.A.aux_lem_17511; have := aux_sym_10729.aux_lem_25891; have := aux_sym_1633.aux_decl_579; have log := aux_lem_10590
  have aux_sym_3843 := aux_sym_6929.aux_sym_1633.aux_sym_1194; have := aux_lem_2992
  have : mvpolyMatrixRingHomDef_6 := aux_lem_16303 aux_sym_4826
  have aux_sym_5615 : auxDef_11148 := by apply aux_decl_692 <;> with_reducible assumption
  have gen : aux_sym_8992 := by apply aux_decl_589 <;> with_reducible assumption
  have ta : aux_sym_9778 := by apply AuxNs1277.aux_sym_323 <;> with_reducible assumption
  have aux_sym_9828 : aux_sym_3065.auxDef_11408 := by apply aux_sym_10729.aux_sym_9828 <;> with_reducible assumption
  have aux_sym_7331 : complexDef_296 := by apply aux_sym_10729.aux_lem_959 <;> with_reducible assumption
  have aux_sym_2275 : linearMapComplexDef_21 := by apply aux_sym_10729.aux_lem_5220 <;> with_reducible assumption
  have aux_sym_1282 : auxDef_13874 := by apply aux_sym_2249.aux_lem_885 <;> with_reducible assumption
  have aux_sym_6407 : detNormExpDef := by apply aux_sym_3631.aux_lem_23723 <;> with_reducible assumption
  have ch : ∀ {R}, AuxNs4961.auxDef_150 R → ∃ c ≤ A 9 R, auxDef_648 c := fun a => aux_le_lem_5807 a.1 a.2.1 p a.2.2 r
  have aux_sym_2417 : ∀ {D U₀ R}, AuxNs4961.auxDef_150 R → PrimeStruct S D U₀ R → ∃ c ≤ A 80 R, auxDef_4548 S D c := fun a i => aux_sym_4565 (E.AuxNs712.aux_le_lem_9097 a.1 S _ i.aux_sym_5355.2)
  have aux_sym_5985 : ∀ {D U₀ R}, PrimeStruct S D U₀ R → ∃ c ≤ A 9 R, ∃ n ≤ A 9 R, auxDef_574 S D c n := fun i => i.aux_sym_5212.imp fun _ h => ⟨aux_sym_151 h.1, aux_sym_7933 h.2⟩
  have pl : ∀ {D U₀ D' h_step_45381 R}, AuxNs4961.auxDef_150 R → PrimeStruct S D U₀ R → PrimeStruct S D' h_step_45381 R → ∃ c ≤ A 80 R, auxDef_5888 S D D' c := fun a i i' =>
    aux_decl_311 (B.le_of_log_lem (aux_sym_7269 a.1) (ch a) h_step_21356 ne aux_sym_4826 log h_step_52353 (aux_sym_151 i.sz.1) (aux_sym_151 i'.sz.1) (aux_sym_5985 i) (aux_sym_5985 i'))
  have aux_sym_6833 : ∀ {D U₀ R}, AuxNs4961.auxDef_150 R → PrimeStruct S D U₀ R → ∃ N ≤ A 80 R, ∃ ζ, aux_sym_1701 (A 80 R) ζ ∧ ∃ c ≤ A 80 R, auxDef_4389 S D U₀ c N ζ := fun a i => by
    have : E.aux_sym_8136 → auxDef_1838 := fun _ => (ch a).imp fun _ h => h.2
    obtain ⟨r₀, b, _, r2, aux_sym_8675, ⟨c, c', b', ζ, z, aux_sym_3262⟩, -⟩ := i.aux_sym_3262
    exact ⟨r₀, aux_sym_151 b, ζ, aux_sym_7446 z (aux_sym_151 le_rfl), aux_decl_311 (B.le_of_prime_log_lem_2 (aux_sym_7269 (j := 15) a.1) aux_sym_5655 aux_sym_1633.aux_sym_4724 aux_sym_4826 log h_step_52353 aux_sym_7536 aux_sym_5615 aux_sym_7331
      (by apply B.of_log_lem_25 <;> with_reducible assumption) x rk i.aux_sym_10991 r2 aux_sym_8675 (aux_sym_151 b') aux_sym_3262 (aux_sym_4565 (E.AuxNs712.aux_le_lem_7967 a.1 S _ i.aux_sym_5355.1))
        (aux_decl_311 (aux_sym_10729.le_of_det_lem_11 (aux_sym_7269 a.1) h_step_52353 _ (aux_sym_151 i.sz.1) (det_le_lem_20 a.1 i.sz))))⟩
  refine ⟨fun D U₀ R a i => aux_decl_311 (aux_sym_6115.aux_lem_18134 (aux_sym_7269 a.1) h_step_21356 mk aux_sym_3843 aux_sym_5615 log aux_sym_10256 ty (aux_sym_2417 a i) (pl a i i) (aux_sym_6833 a i)
    (aux_decl_311 (aux_sym_10729.aux_lem_24215 (aux_sym_7269 a.1) aux_sym_5655 D (aux_sym_151 i.sz.1) (det_le_lem_20 a.1 i.sz)))), fun D D' U₀ h_step_45381 f R a i ⟨cr, aux_sym_10448, lm, _⟩ i' hf => ?_⟩
  have c : E.aux_sym_8136 → auxDef_1838 := fun _ => (ch a).imp fun _ h => h.2
  have : E.aux_sym_8136 → primeComplexDef_5 := fun h => aux_sym_6157.aux_lem_4750 aux_lem_31156 (c h) h_step_21356 aux_sym_10565
  have st : aux_sym_2249.N.auxDef_13633 S := by apply aux_sym_2249.N.aux_sym_10406 <;> with_reducible assumption
  obtain ⟨r₀, b, _, r2, aux_sym_8675, -, aux_sym_3262⟩ := i.aux_sym_3262
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', b', aux_sym_3262⟩ := aux_sym_3262 ⟨by_contra fun e => d.cut.aux_sym_10990.1.1 (funext fun i => absurd i.pos e), d.cut.aux_sym_10990.1.2⟩
  have aux_sym_2756 : AuxNs5718.aux_decl_370 D.n ≤ A 4 R := aux_sym_255 a.1 (aux_sym_3081 a.1 (aux_sym_9569 a.1 (AuxNs4961.ad a.1 (aux_sym_151 i.sz.1) (aux_sym_2745 a.1 (by decide))) (aux_sym_151 i.sz.1))) (aux_sym_3081 a.1 (aux_sym_151 i.sz.1))
  have t := AuxNs1277.aux_le_lem_8457 a.1 D i.sz lm
  exact aux_decl_311 (aux_sym_6115.aux_le_lem_3784 (aux_sym_7269 a.1) h_step_21356 mk aux_sym_3843 (st x.ar.2.1 rk ty) (aux_sym_2417 a i) (aux_sym_2417 a i') (pl a i i') (aux_sym_6833 a i) (aux_sym_6833 a i') (aux_sym_151 b)
    (aux_decl_311 (aux_sym_6115.le_of_prime_log_lem_3 (aux_sym_7269 a.1) aux_sym_2275 aux_lem_29410 log h_step_21356 aux_sym_5615 aux_sym_3843 ty (aux_lem_25563 a.1 aux_sym_10256 aux_sym_5655 aux_sym_5615 D aux_sym_10448) (aux_sym_151 b) r2 aux_sym_8675 (aux_sym_151 b') aux_sym_3262))
    (aux_decl_311 (aux_sym_2249.aux_le_lem_3849 (aux_sym_7269 (j := 41) a.1) (aux_sym_4565 (ch a)) h_step_21356 aux_sym_10565 aux_sym_4826 aux_sym_1282 aux_sym_7536 gen aux_sym_5615 aux_lem_2992 aux_sym_9828 aux_sym_3065.A.aux_sym_2297 S ty (aux_sym_151 hf) D (aux_sym_151 i.sz.1)
      (aux_decl_311 (aux_sym_3631.le_of_det_lem_6 (aux_sym_7269 (j := 29) a.1) aux_sym_6407 aux_sym_7536 gen aux_sym_5615 S x.ar.2.2.2.2.2.2.2 ty D (aux_sym_151 i.sz.1) (up (det_le_lem_20 a.1 i.sz)) (aux_sym_4565 t)
        (aux_decl_311 (aux_le_lem_9122 (aux_sym_7269 (j := 15) a.1) D (aux_sym_151 i.sz.1) (up aux_sym_2756) (aux_decl_311 (aux_sym_4847 _ _ (aux_sym_7269 (j := 6) a.1) (aux_sym_255 a.1 (AuxNs4961.ad a.1 aux_sym_2756 (aux_sym_2745 a.1 (by decide)))
          (AuxNs4961.ad a.1 (AuxNs4961.ad a.1 (aux_sym_2745 a.1 (by decide)) (aux_sym_151 i.sz.1)) (aux_sym_151 i.sz.1))))))))) (aux_sym_4565 t)))
    (aux_sym_6115.of_log_lem_36 lv aux_sym_5655 aux_sym_10729.aux_sym_3681 aux_lem_21571 aux_sym_7536 log aux_lem_31156 ta aux_sym_9828 aux_sym_5615 gen aux_sym_3843 x.aux_sym_3262.2.2.2.2.1 ty D' D _))
end aux_sym_4729.AuxNs4961
