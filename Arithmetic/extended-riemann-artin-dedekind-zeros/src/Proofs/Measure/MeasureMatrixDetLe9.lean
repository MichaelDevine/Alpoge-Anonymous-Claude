module
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Measure.MeasureDistNnrealLe11
public import Proofs.Measure.MeasureFilterEnnrealEq7
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolySubmodule2
public import Proofs.Prime.PrimeNnrealFinsetEq3
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Measure.MeasurePolyMatrixEq16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {k : ℕ}

private theorem dist_le_lem_227 (R : ℕ) (a b : w.A.M.F) :
    dist (aux_sym_10033.aux_decl_664 R a) (aux_sym_10033.aux_decl_664 R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (aux_sym_127 (w.A.M.Sub Unit)) = 1 := by rw [aux_eq_lem_4943]; simp
  have ha := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (a.aux_decl_133 (R : ℝ≥0))
  have hb := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (b.aux_decl_133 (R : ℝ≥0))
  have hc : dist (a.aux_decl_133 (R : ℝ≥0)) (b.aux_decl_133 (R : ℝ≥0)) ≤ dist a b := by
    simpa using (aux_sym_6440.of_nnreal_lem_366 (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold aux_sym_10033.aux_decl_664
  refine (dist_triangle4 _ (a.aux_decl_133 (R : ℝ≥0)) (b.aux_decl_133 (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.aux_decl_133 (R : ℝ≥0))]
  linarith

private theorem of_finset_lem_49 {J : Finset aux_sym_247} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F J) Unit (u.step t)) (t : ℝ) :
    AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F J) Unit ((aux_sym_10033.aux_decl_664 R u).step t) := by
  rw [(aux_sym_10033.aux_lem_6400 R u).1 t, AuxNs1007.aux_lem_14072]
  split_ifs
  · exact AuxStruct26.AuxNs457.top Unit
  · exact hu _
  · exact AuxStruct26.AuxNs457.bot Unit

private theorem dist_le_of_matrix_det_lem_3 {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1)
    (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hy' : ∀ v, aux_sym_10033.AuxNs2652 (y' v) R')
    (hs : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, aux_sym_34 A (y v)) (hX : ∀ v, aux_sym_34 X (y' v))
    {I I' : Finset aux_sym_247} (hAI : DependsOn A (I : Set aux_sym_247)) (hXI : DependsOn X (I' : Set aux_sym_247))
    (hd : Disjoint I I') :
    dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => y v ⊞₂ y' v) (R + R') hs).aux_sym_228.aux_sym_347 p)
        ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_228.aux_sym_347 p ⊞₂ (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y' R' hy').aux_sym_228.aux_sym_347 p) ≤ 10 * k := by
  classical
  have hyI : ∀ v, AuxNs6681 I (y v) := fun v => (hA v).aux_sym_7447 hAI
  have h_step_17455 : ∀ v, AuxNs6681 I' (y' v) := fun v => (hX v).aux_sym_7447 hXI
  choose J u hu aux_sym_5952 hw using fun v =>
    MeasureDistNs18.dist_finset_le_lem_12 (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    MeasureDistNs18.dist_finset_le_lem_12 (w := w) (A := I ∪ J₁) (h_step_17455 v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with h_step_18401
  have h_step_33392 : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn h_step_50172
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (aux_sym_5952 v) aux_sym_6589 (Finset.mem_sdiff.2 ⟨h_step_50172, Finset.disjoint_right.1 hd h_step_50172⟩)
  have h_step_43972 : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, aux_sym_6589⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) aux_sym_6589
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, h_step_33392 n hn⟩)
  have hw₁ : ∀ v t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F J₁) Unit ((u v).step t) := fun v t =>
    AuxStruct26.AuxNs457.mono (fun U hU => AuxStruct26.AuxNs457.gen (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    AuxStruct26.AuxNs457.mono (fun U hU => AuxStruct26.AuxNs457.gen (subset_of_finset_lem_5 (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => aux_sym_10033.aux_decl_664 R (u v) with h_step_16160
  set z' : Fin k → w.A.M.F := fun v => aux_sym_10033.aux_decl_664 R' (u' v) with h_step_30703
  have hz : ∀ v, aux_sym_10033.AuxNs2652 (z v) R := fun v => aux_sym_10033.aux_lem_6400 R (u v)
  have hz' : ∀ v, aux_sym_10033.AuxNs2652 (z' v) R' := fun v => aux_sym_10033.aux_lem_6400 R' (u' v)
  have hzs : ∀ v, aux_sym_10033.AuxNs2652 (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have h_step_24935 : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := dist_le_lem_227 R (y v) (u v)
    rw [(hy v).aux_decl_664] at h
    linarith [hu v]
  have h_step_30464 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := dist_le_lem_227 R' (y' v) (u' v)
    rw [(hy' v).aux_decl_664] at h
    linarith [hu' v]
  set E := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap z R hz with hE
  set E' := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap z' R' hz' with h_step_42058
  set E'' := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => z v ⊞₂ z' v) (R + R') hzs with h_step_311
  have aux_sym_1264 : E''.aux_sym_228.aux_sym_347 p = E.aux_sym_228.aux_sym_347 p ⊞₂ E'.aux_sym_228.aux_sym_347 p :=
    aux_sym_279.eq_of_finset_lem_179 w.A E E' E'' J₁ J₂ h_step_43972 (fun v a => of_finset_lem_49 R (hw₁ v) a)
      (fun v a => of_finset_lem_49 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set aux_sym_2073 := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy with h_step_12033
  set h_step_25515 := matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y' R' hy' with h_step_36128
  have h1 : dist (D.aux_sym_228.aux_sym_347 p) (E''.aux_sym_228.aux_sym_347 p) ≤ k * (9 / 2) := by
    refine (aux_sym_10033.dist_sum_le_lem_20 D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [aux_sym_10020.dist_lem_19 (y v) (y' v) (z v) (z' v), h_step_24935 v, h_step_30464 v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.aux_sym_228.aux_sym_347 p) (aux_sym_2073.aux_sym_228.aux_sym_347 p) ≤ k * (9 / 4) := by
    refine (aux_sym_10033.dist_sum_le_lem_20 E aux_sym_2073 rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (aux_sym_2073.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact h_step_24935 v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.aux_sym_228.aux_sym_347 p) (h_step_25515.aux_sym_228.aux_sym_347 p) ≤ k * (9 / 4) := by
    refine (aux_sym_10033.dist_sum_le_lem_20 E' h_step_25515 rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (h_step_25515.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact h_step_30464 v
      _ = k * (9 / 4) := by simp
  have h4 := aux_sym_10020.dist_lem_19 (E.aux_sym_228.aux_sym_347 p) (E'.aux_sym_228.aux_sym_347 p) (aux_sym_2073.aux_sym_228.aux_sym_347 p) (h_step_25515.aux_sym_228.aux_sym_347 p)
  have h5 := dist_triangle (D.aux_sym_228.aux_sym_347 p) (E''.aux_sym_228.aux_sym_347 p) (aux_sym_2073.aux_sym_228.aux_sym_347 p ⊞₂ h_step_25515.aux_sym_228.aux_sym_347 p)
  rw [aux_sym_1264] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.aux_sym_228.aux_sym_347 p) (aux_sym_2073.aux_sym_228.aux_sym_347 p ⊞₂ h_step_25515.aux_sym_228.aux_sym_347 p) ≤ 10 * k
  linarith

theorem dist_le_of_matrix_det_lem_5 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (aux_sym_6395 : ∀ v, (aux_sym_9587 v).det = 1) (hap : Pairwise fun v v' => aux_sym_9587 v 0 0 * aux_sym_9587 v' 0 1 - aux_sym_9587 v 0 1 * aux_sym_9587 v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (aux_sym_2202 : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, aux_sym_9587 v 0 0 * pt.1 + aux_sym_9587 v 0 1 * pt.2 ≠ 0)
    {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h_step_34477 : AuxNs2909 (aux_sym_352 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hy' : ∀ v, aux_sym_10033.AuxNs2652 (y' v) R')
    (hs : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, aux_sym_34 A (y v)) (hX : ∀ v, aux_sym_34 X (y' v)) :
    dist ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => y v ⊞₂ y' v) (R + R') hs).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y R hy).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap y' R' hy').aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := aux_sym_2202.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, aux_sym_5952⟩ := h_step_34477.1
  have h_step_23792 : DependsOn X (J : Set aux_sym_247) := by
    intro ω ω' h
    exact congrArg Prod.snd (aux_sym_5952 h)
  obtain ⟨g₀, I', h_step_42495, hex⟩ := finset_exists_lem_3 J J
  have h_step_27284 : DependsOn (aux_decl_574 g₀ X) (I' : Set aux_sym_247) := by
    have h := hex.finset_lem (J := ∅) (by simp) (Z := X) (by simpa using h_step_23792)
    simpa using h
  have h_step_37372 : DependsOn A (J : Set aux_sym_247) := by
    intro ω ω' h
    exact congrArg Prod.fst (aux_sym_5952 h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_step_42495).1.symm
  have h_step_43301 : AuxNs2909 A := aux_sym_1069.aux_sym_9113 h_step_34477
  have hUY : AuxNs2909 (aux_decl_574 g₀ X) := (aux_sym_1069.aux_sym_10511 h_step_34477).aux_decl_574 g₀
  have h_step_44914 : AuxNs2909 (aux_sym_352 A (aux_decl_574 g₀ X)) := aux_sym_3104.2 ⟨h_step_43301, hUY, of_finset_lem_76 h_step_37372 h_step_27284 hdisj⟩
  obtain ⟨g, hgA, h_step_40088⟩ := aux_sym_1069.aux_lem_2523 h_step_34477.1 h_step_44914.1 (aux_sym_1069.aux_lem_22646 h_step_34477 h_step_44914)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, aux_sym_34 (aux_decl_574 g₀ X) (g • y' v) := fun v => by
    rw [← h_step_40088]
    exact (hX v).smul g
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (g • y v) R := fun v => AuxNs1028.AuxNs2793.aux_lem_1490 (hy v) g
  have hint' : ∀ v, aux_sym_10033.AuxNs2652 (g • y' v) R' := fun v => AuxNs1028.AuxNs2793.aux_lem_1490 (hy' v) g
  have hints : ∀ v, aux_sym_10033.AuxNs2652 (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    AuxNs1028.AuxNs2793.aux_lem_1490 (hs v) g
  have aux_sym_903 : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toAuxStruct53.aux_eq_lem_10995 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← aux_sym_903 v]
    exact hints v
  have key := dist_le_of_matrix_det_lem_3 aux_sym_9587 aux_sym_6395 hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_step_37372 h_step_27284 hdisj
  have aux_sym_5829 : ∀ (u₁ aux_sym_2424 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, aux_sym_10033.AuxNs2652 (u₁ v) S)
      (h₂ : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_2424 v) S), u₁ = aux_sym_2424 →
      (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap u₁ S h₁).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap aux_sym_2424 S h₂).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ aux_sym_2424 S h₁ h₂ e
    subst e
    rfl
  have aux_sym_10448 : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, aux_sym_10033.AuxNs2652 (u v) S)
      (hgu : ∀ v, aux_sym_10033.AuxNs2652 (g • u v) S),
      (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => g • u v) S hgu).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap u S hu).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    aux_sym_10033.aux_eq_lem_1171 (w.A.act.hom g) (w.A.fld_1840 g Unit) (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap u S hu)
      (matrixDetDef_15 aux_sym_9587 aux_sym_6395 hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have aux_sym_10280 := aux_sym_10448 (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := aux_sym_10448 y' R' hy' hint'
  have aux_sym_2639 := aux_sym_10448 y R hy hint
  have L1 := aux_sym_5829 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (aux_sym_903 v).symm)
  have aux_sym_6390 := aux_sym_5829 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans aux_sym_10280, E2, aux_sym_6390.symm.trans aux_sym_2639] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toAuxStruct53.aux_eq_lem_10995 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end aux_sym_10207.AuxNs207
