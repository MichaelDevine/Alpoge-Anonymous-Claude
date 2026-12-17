module
public import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixZmodDefs3
import Proofs.Measure.MeasureMatrixFilter12
import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs3899
variable {M : aux_sym_3844.{0} ℚ} {T : aux_sym_223} (b : AuxNs3899 M T) {K : Type} [Field K] (r : T.aux_sym_5890 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def aux_sym_27 : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.aux_sym_2528

private theorem aux_sym_208 (S : M.Sub ι) : b.aux_sym_2528 S ∈ T.C ι := (b.pure S).1.1
private theorem aux_le_lem_7226 (S : M.Sub ι) : b.aux_sym_2528 S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem aux_eq_lem_9788 (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (b.aux_sym_27 r S) = aux_sym_3844.aux_sym_6360 S :=
  (r.fld_1942 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S)).trans (b.pure S).2

private theorem aux_sym_1430 (S : M.Sub ι) (S' : M.Sub κ) :
    b.aux_sym_27 r (S.aux_sym_6126 S' : M.Sub (ι ⊕ κ)) = (b.aux_sym_27 r S).aux_sym_6126 (b.aux_sym_27 r S') := by
  show r.ρ (b.aux_sym_2528 _) = (r.ρ (b.aux_sym_2528 S)).aux_sym_6126 (r.ρ (b.aux_sym_2528 S'))
  rw [b.aux_sym_6126, r.fld_2219 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S) _ (b.aux_sym_208 S') (b.aux_le_lem_7226 S')]

private theorem aux_sym_8319 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.aux_sym_27 r S).map (aux_sym_9362 K t) ≤ b.aux_sym_27 r (S.map (aux_sym_9362 ℚ t)) ∧
    r.M.rel (b.aux_sym_27 r (S.map (aux_sym_9362 ℚ t))) ((b.aux_sym_27 r S).map (aux_sym_9362 K t)) ≤
      T.rel (b.aux_sym_2528 (S.map (aux_sym_9362 ℚ t))) ((b.aux_sym_2528 S).map t) := by
  show (r.ρ (b.aux_sym_2528 S)).map _ ≤ r.ρ (b.aux_sym_2528 _) ∧ r.M.rel (r.ρ (b.aux_sym_2528 _)) ((r.ρ (b.aux_sym_2528 S)).map _) ≤ _
  rw [← r.matrix_fld_8 t _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.aux_eq_lem_11286 (b.aux_sym_208 _) (b.aux_le_lem_7226 _) (T.matrix_fld_28 t _ (b.aux_sym_208 S)) ((b.map t S).trans (b.aux_le_lem_7226 _))]
  exact AuxStruct318.aux_le_lem_9646 _ _ le_sup_left

private theorem aux_eq_lem_12486 {S S' : M.Sub ι} (h : b.aux_sym_2528 (S ⊔ S') = b.aux_sym_2528 S ⊔ b.aux_sym_2528 S') :
    aux_sym_3844.aux_sym_6360 (b.aux_sym_27 r S ⊓ b.aux_sym_27 r S') = aux_sym_3844.aux_sym_6360 (S ⊓ S') := by
  have e : b.aux_sym_27 r S ⊔ b.aux_sym_27 r S' = b.aux_sym_27 r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.aux_sym_2528 _)
    rw [h, r.fld_635 _ (b.aux_sym_208 S) (b.aux_le_lem_7226 S) _ (b.aux_sym_208 S') (b.aux_le_lem_7226 S')]
  have h1 := aux_sym_3844.aux_eq_lem_14465 (b.aux_sym_27 r S) (b.aux_sym_27 r S')
  have h2 := aux_sym_3844.aux_eq_lem_14465 S S'
  rw [e, b.aux_eq_lem_9788 r, b.aux_eq_lem_9788 r, b.aux_eq_lem_9788 r] at h1
  linarith

private theorem i_sup_of_matrix_lem_2 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (M := r.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun j => aux_sym_9362 K v j i) (b.aux_sym_27 r (U i))) =
      T.aux_sym_332 (AuxStruct26.Sub.aux_decl_369 v fun i => b.aux_sym_2528 (U i)) := by
  have hV : ∀ i, b.aux_sym_2528 (U i) ∈ T.C Unit ∧ b.aux_sym_2528 (U i) ≤ T.o.pow Unit := fun i => ⟨b.aux_sym_208 _, b.aux_le_lem_7226 _⟩
  have hs : AuxStruct26.Sub.aux_decl_369 v (fun i => b.aux_sym_2528 (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.aux_le_lem_7226 _)
  rw [← r.fld_1942 _ (T.mem_of_matrix_lem_32 v fun i => (hV i).1) hs, r.eq_of_matrix_lem_680 v hV, AuxStruct26.Sub.aux_decl_369,
    Finset.sup_univ_eq_iSup]
  rfl

end AuxNs3899

namespace aux_sym_142.aux_sym_141
variable {Z : aux_sym_142} {P : ℕ} [hP : Fact P.Prime] (D : Z.aux_sym_141 P) (r : D.R.T.aux_sym_5890 (ZMod P))

private theorem aux_decl_333 {a : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.aux_sym_6286.aux_sym_27 r S) = D.aux_sym_6286.aux_sym_27 r ((Z.auxDef_8100.act.hom g).app Unit S)) :
    Z.auxDef_8100.AuxNs293 r.M (D.aux_sym_6286.aux_sym_27 r) a where
  aux_sym_6360 := D.aux_sym_6286.aux_eq_lem_9788 r
  top := by
    show r.ρ (D.aux_sym_6286.aux_sym_2528 (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.aux_sym_6286.aux_eq_lem_9487 Z.auxDef_8100.mass, r.aux_eq_lem_8404]
  act := ha
  pair x x' hx hx' c c' := by
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
    exact D.aux_sym_6286.aux_eq_lem_12486 r (D.aux_lem_32992 Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, aux_sym_9362 (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [aux_sym_9362]⟩
    have e1 : ∀ i, D.aux_sym_6286.aux_sym_2528 ((Z.F (cp.pow (x i))).step (a' i)) = D.R.aux_sym_7026 _ _ :=
      fun i => D.fld_2462 _ _ (cp.list_lem_20 (h i)).1
    have e2 : ∀ i, D.aux_sym_6286.aux_sym_2528 ((Z.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a' i)) = D.R.aux_sym_7026 _ _ :=
      fun i => D.fld_2462 _ _ (cp.list_lem_20 (h i)).2
    have aux_sym_5336 := D.aux_sym_6286.i_sup_of_matrix_lem_2 r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have aux_sym_5555 := D.aux_sym_6286.i_sup_of_matrix_lem_2 r w fun i => (Z.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at aux_sym_5336 aux_sym_5555
    exact aux_sym_5336.trans ((D.list_of_matrix_lem Fact.out cp w x a' h).trans aux_sym_5555.symm)

theorem zmod_nonempty_lem : Nonempty (AuxNs353 Z.auxDef_8100 D.aux_sym_6286 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.zmod_nonempty_of_prime_lem_2 P (D.aux_lem_13515 Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.aux_lem_23046 ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.aux_sym_6286.aux_sym_27 r S) = D.aux_sym_6286.aux_sym_27 r ((Z.auxDef_8100.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.aux_sym_6286.aux_sym_208 S) (D.aux_sym_6286.aux_le_lem_7226 S)).trans
      (congrArg r.ρ (D.aux_sym_8677 Fact.out g S))
  have hc := D.aux_decl_333 r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.aux_decl_200, D.aux_sym_6286.aux_sym_27 r, D.aux_sym_6286.aux_eq_lem_9788 r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.aux_sym_6286.aux_sym_1430 r, D.aux_sym_6286.aux_sym_8319 r⟩⟩
end aux_sym_142.aux_sym_141

end aux_sym_4249
