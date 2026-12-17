module

public import Proofs.Measure.MeasurePolyDet
import Proofs.Measure.MeasurePolyPrime

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs1811
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
theorem aux_eq_lem_453 {k : ℕ} (D : AuxStruct29 M k) (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : aux_sym_7634 N z R s = D.aux_sym_228.aux_sym_347 (aux_sym_283 s) := by
  rw [AuxNs4948.aux_eq_lem_453 (nd := ⟨nd, aux_injective_lem_216 D hg⟩) hN]
  exact (aux_eq_lem_12281 _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).aux_decl_664.symm.trans (congrArg (aux_decl_664 R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) (s : OnePoint K)
omit [Infinite K] in
theorem eq_of_zmod_lem_126 [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    aux_sym_196 p e (aux_sym_138 (K := K) p v) = aux_sym_138 p v ∧ (AuxNs1460.aux_decl_111 K p).up e (aux_sym_138 (K := K) p v) = aux_sym_138 p v := by
  have up : (AuxNs1460.aux_decl_111 K p).up e (aux_sym_138 (K := K) p v) = aux_sym_138 p v := by
    cases v with
    | infty => rfl
    | coe a => exact (aux_eq_lem_2871 p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, aux_sym_196, AuxNs1460.aux_eq_lem_7641, up], up⟩
theorem tendsto_nhds_lem_93 : Tendsto (aux_sym_4697 (AuxNs1460.aux_decl_111 K p) N z s) atTop (𝓝 (aux_sym_10283 p N z s)) := by
  rw [(of_finset_lem_192 N).aux_eq_lem_5720, (of_finset_lem_192 N).aux_lem_4977]
  exact tendsto_nhds_lem_207 ..
theorem aux_eq_lem_4451 {R : ℕ} (hz : ∀ v ∈ N, AuxNs2652 (z v) R) : aux_sym_10283 p N z s = aux_sym_7634 N z R s := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_eq_lem_453]
  exact aux_eq_lem_1419 _ _ _ _ fun v => hz _ ((of_finset_lem_192 N).aux_sym_208 v)
theorem aux_eq_lem_16461 {k : ℕ} (D : AuxStruct29 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : aux_sym_10283 p N z s = D.aux_sym_228.aux_sym_347 (aux_sym_283 s) := by
  have hR : ∀ v, D.R v ≤ D.aux_sym_5734 := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [aux_eq_lem_4451 p N z s (R := D.aux_sym_5734) fun v aux_sym_6589 => ?_, aux_eq_lem_453 D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 aux_sym_6589
  exact hz i ▸ (D.int i).mono (hR i)
theorem aux_eq_lem_12947 (h : ∀ v ∈ N, z v = z' v) : aux_sym_10283 p N z s = aux_sym_10283 p N z' s := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977]
  exact congrArg (filterDef_3 p _ · s) (funext fun v => h _ ((of_finset_lem_192 N).aux_sym_208 v))
theorem eq_of_finset_lem_73 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    aux_sym_10283 p N' z s = aux_sym_10283 p N z s := by
  obtain ⟨e, he, off⟩ := (of_finset_lem_192 N).aux_lem_17536 (of_finset_lem_192 N') h
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N').aux_lem_4977]
  exact aux_eq_lem_16645 _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((of_finset_lem_192 N').aux_sym_208 w) (off w hw)
theorem dist_sum_le_lem_6 : dist (aux_sym_10283 p N z s) (aux_sym_10283 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).sum_lem_2]
  exact dist_sum_le_lem_36 ..
theorem aux_eq_zero_lem_1539 : aux_sym_10283 p N (fun _ => (0 : aux_sym_6424 M)) s = 0 := by
  rw [(of_finset_lem_192 N).aux_lem_4977, aux_eq_lem_16645 p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, aux_eq_zero_lem_1996]
theorem sum_le_lem_265 : aux_sym_2804 (aux_sym_10283 p N z s) ≤ ∑ v ∈ N, aux_sym_2804 (z v) := by
  simpa only [aux_eq_zero_lem_1539, aux_sym_2804] using dist_sum_le_lem_6 p N z (fun _ => 0) s
theorem sum_le_lem_121 (u : aux_sym_6424 M) : ∑ v ∈ N, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_10283 p N z s) u := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).sum_lem_2]
  exact sum_le_lem_398 ..
theorem sum_eq_lem_879 : (aux_sym_10283 p N z s).aux_sym_181 = ∑ v ∈ N, (z v).aux_sym_181 := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).sum_lem_2, sum_eq_lem_700]
theorem aux_eq_lem_3219 (s' : OnePoint K) : (aux_sym_10283 p N z s).aux_decl_3 = (aux_sym_10283 p N z s').aux_decl_3 := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977]
  exact aux_eq_lem_10761 ..
theorem aux_eq_lem_14450 (s' : OnePoint K) : aux_sym_2804 (aux_sym_10283 p N z s) = aux_sym_2804 (aux_sym_10283 p N z s') :=
  (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, aux_eq_lem_3219 p N z s s'])
theorem aux_le_lem_2728 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (aux_sym_10283 p N z s).step a ≤ (aux_sym_10283 p N z' s).step a := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977]
  exact aux_le_lem_9121 _ _ _ _ _ (fun v => h _ ((of_finset_lem_192 N).aux_sym_208 v)) a
theorem sum_eq_lem_288 (c : OnePoint K → ℝ) :
    aux_sym_10283 p N (fun v => (z v).aux_sym_366 (c v)) s = (aux_sym_10283 p N z s).aux_sym_366 (∑ v ∈ N, c v) := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).sum_lem_2, sum_eq_lem_380]
theorem aux_eq_lem_6162 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : aux_sym_10283 p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [AuxNs4948.aux_lem_4977 (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], aux_eq_lem_12717]
  rfl
theorem aux_eq_lem_1620 (a : OnePoint K) : aux_sym_10283 p {a} z s = z a := by
  rw [AuxNs4948.aux_lem_4977 (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    aux_eq_lem_12139]
  rfl
theorem nnreal_lem_19 [DecidableEq (OnePoint K)] (e : ℕ) :
    aux_sym_10283 p (N.image (aux_sym_196 p e)) (fun v => (p : ℝ≥0) ^ e • z ((AuxNs1460.aux_decl_111 K p).up e v)) (aux_sym_196 p e s) =
      (p : ℝ≥0) ^ e • aux_sym_10283 p N z s := by
  rw [(of_finset_lem_192 N).aux_lem_4977, AuxNs4948.aux_lem_4977 (N := N.image (aux_sym_196 p e)) ((of_finset_lem_192 N).aux_decl_226 (auxDef_6540 _ e)),
    ← nnreal_eq_lem_26 (K := K), ← aux_eq_lem_16330]
  simp only [Function.Embedding.trans_apply, auxDef_6540, Function.Embedding.coeFn_mk, AuxNs1460.aux_eq_lem_7907]
theorem nnreal_of_zmod_finset_lem [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    aux_sym_10283 p (C.map (aux_sym_138 p)) (fun v => (p : ℝ≥0) ^ e • z v) (aux_sym_196 p e s) =
      (p : ℝ≥0) ^ e • aux_sym_10283 p (C.map (aux_sym_138 p)) z s := by
  classical
  have fixed : (C.map (aux_sym_138 p)).image (aux_sym_196 p e) = C.map (aux_sym_138 (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (eq_of_zmod_lem_126 p e v).1
  rw [← nnreal_lem_19, fixed]
  refine aux_eq_lem_12947 _ _ _ _ _ fun v aux_sym_6589 => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [(eq_of_zmod_lem_126 p e c).2]
theorem aux_eq_lem_11481 [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    aux_sym_10283 p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = aux_sym_10283 p N z s := by
  rw [(of_finset_lem_192 N).aux_lem_4977,
    AuxNs4948.aux_lem_4977 (N := N.image (γ • ·)) ((of_finset_lem_192 N).aux_decl_226 (MulAction.toPerm γ).toEmbedding),
    aux_eq_lem_14796 p (aux_sym_329 N) _ s γ fun _ => rfl]
  simp
theorem aux_eq_lem_12801 {M' : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom M'.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M') (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    aux_sym_10283 p N (fun v => aux_sym_3844.aux_decl_926 φ hφ (z v)) s = aux_sym_3844.aux_decl_926 φ hφ (aux_sym_10283 p N z s) := by
  rw [(of_finset_lem_192 N).aux_lem_4977, (of_finset_lem_192 N).aux_lem_4977, aux_eq_lem_9474]
end aux_sym_4249.aux_sym_1256
