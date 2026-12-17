import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyMatrix12
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq16
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly11
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem

set_option autoImplicit false
namespace aux_sym_7646.B
open MvPolynomial hiding funext
open aux_sym_6445 AuxNs5267.aux_sym_2504.J
theorem aux_lem_7096 : AlgHomStruct → intermediateFieldDerivationRingHomDef_7 → derivationDef_43 := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m aux_sym_10448 aux_sym_5926 V y D ⟨hV, un, v3, aux_sym_5719⟩ aux_sym_4243
  obtain ⟨c, -, hc⟩ := o.fld_1881
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m aux_sym_10448 q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m aux_sym_10448 q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.aux_sym_8186 N n O _).2 aux_sym_10448).2.2 inferInstance
  have aux_sym_6346 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, h_step_13270, aux_sym_10766⟩ := aux_sym_7646.W.AuxNs6006.aux_lem_27953 o.sat m
  obtain ⟨ψ, hψ, aux_sym_398⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have aux_sym_5889 : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (aux_sym_398 _).symm.trans ((aux_sym_5926.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [aux_sym_398] at v3 aux_sym_5719
  generalize I.comap (map O.subtype) = J at aux_sym_10448 v3 aux_sym_5719 st aux_sym_6346
  subst st
  have can : AuxNs3658 n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := aux_sym_10448.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => aux_sym_10766 l ((aux_sym_5926.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have aux_sym_1504 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, aux_sym_1289, aux_sym_9445⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have aux_sym_7014 : ∀ l, z l l = 1 := fun l => (aux_sym_1289 l l).trans (div_self (x0 l))
  have aux_sym_10622 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← aux_sym_9445, IntermediateFieldDerivationNs63.aux_sym_43 ψ h, inv_pow, div_eq_inv_mul]
  have h_step_856 : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [aux_sym_10622 l _ _ (hd j), aux_sym_5889, zero_div]
  have aux_sym_8928 : ∀ l, ∀ f ∈ aux_decl_279 (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((aux_sym_7014 l).symm.trans (congrFun h l)), h_step_856 l⟩)).2
  have aux_sym_4865 : ∀ l, ∀ f ∈ aux_decl_279 (aux_decl_279 (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, aux_sym_8928 l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, aux_sym_7014, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize aux_decl_279 (aux_decl_279 (gen G) ⊔ Ideal.span {C π}) = P at v3 aux_sym_5719 aux_sym_4865
  have aux_sym_6534 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [aux_sym_10622 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (aux_sym_6534 l f k h).1).eq_of_not_lt (mt (aux_sym_6534 l f k h).2.1 a)
  have h_step_9564 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (aux_sym_6534 l (X j) 1 (isHomogeneous_X _ j)).1
  have h_step_34364 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (aux_sym_6534 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have aux_sym_7565 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (aux_sym_14 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := aux_sym_6445.aux_sym_7269 U x0
    simp only [← aux_sym_1289] at hl
    obtain ⟨φ, w, -, b, e⟩ := aux_sym_7063 ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.fld_2260 N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (aux_sym_7014 l))) fun j => Subtype.ext ((e _).trans (h_step_856 l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have aux_sym_6388 : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), aux_sym_14 G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (aux_sym_7980 D u) ≤ V.valuation (aux_sym_7980 D fun k => z l (S k)) := fun l S ι κ a r u hu => aux_sym_6445.bound D fun i => by
    have k := eval_mem_of_mvpoly_matrix_lem D ψ h_step_34364 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_step_9564 l) (fun i => G (ι i)) κ (fun i => h_step_856 l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => aux_sym_6445.aux_sym_3308 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, aux_sym_7014, show aux_sym_6445.aux_sym_3308 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, aux_sym_8407, aux_sym_6691, aux_sym_5404, e⟩ := aux_sym_5719 _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← aux_sym_10622 l f s aux_sym_8407, ← aux_sym_10622 l g s aux_sym_6691]
    exact aux_sym_10745 D (a := ⟨_, (aux_sym_6534 l f s aux_sym_8407).1⟩) (b := ⟨_, (aux_sym_6534 l g s aux_sym_6691).1⟩) (aux_lem_29649.1 (v1 l g s aux_sym_6691 aux_sym_5404)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, aux_sym_6518, -, u₀, r₀⟩ := aux_sym_7565 V h_step_34364
  have c₀ := aux_sym_6388 l₀ S₀ ι₀ aux_sym_6518 (fun h => ((aux_sym_6534 l₀ _ _ (hm ι₀ aux_sym_6518)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := matrix_det_ne_zero_of_alg_hom_lem D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) aux_sym_4243.dual
  have aux_sym_9724 := nz u0 (c₀ u hu)
  refine ⟨_, aux_sym_9724, c₀, fun M g aux_sym_1573 le U hU => ?_⟩
  have h_step_45678 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, h_step_21575, aux_sym_5034, r⟩ := aux_sym_7565 U h_step_45678
  refine ⟨fun k => z l (S k), fun k => h_step_21575 _, ?_⟩
  rw [one_mul]
  have h_step_34112 : aux_sym_9017.AuxStruct153 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ AuxNs5650.aux_decl_401 n) := by
    have := AuxNs5650.aux_sym_4243 (AuxNs5650.aux_decl_401 n) aux_sym_4243
    rwa [show y ∘ AuxNs5650.aux_decl_401 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (aux_sym_14 G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (aux_sym_7980 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← aux_sym_9445] at e
    simp only [aux_sym_1289] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨aux_sym_1504, aux_sym_5889⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_34112
      (AuxNs5650.aux_sym_1573 (AuxNs5650.aux_decl_401 n) aux_sym_1573) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (aux_sym_7916 ir hU i) h_step_21575 aux_sym_5034
  have h_step_25727 : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => h_step_45678 _) h_step_21575
  obtain ⟨δ0, -, h_step_16903⟩ := aux_lem_29649.1 aux_sym_5034
  have le' := aux_sym_6388 l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := aux_sym_4865 l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (aux_sym_14 G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (h_step_25727 t) h_step_16903)) r _ fun k => h_step_9564 l₀ (S₀ k)
  have h_step_16186 := nz aux_sym_9724 le'
  have h_step_2746 := (aux_iff_lem_253 h_step_16186 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨h_step_37178, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have aux_sym_9204 : aux_decl_279 (gen (aux_sym_10091 O.subtype G)) = I := by
    rw [h_step_37178]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans aux_sym_6346.le)).trans h_step_13270.le) (aux_sym_6346.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := IntermediateFieldDerivationNs63.aux_sym_4111 (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have aux_sym_1795 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.aux_sym_2012 N _ d' K R _ (aux_sym_10091 O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨aux_sym_1504, fun f k h => (SetLike.ext_iff.1 aux_sym_9204 f).trans (aux_sym_5926.1 f k h)⟩ (x0 l)
  have aux_sym_6050 := o.fld_2570 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have aux_sym_3952 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (aux_sym_1289 l j).symm⟩
  have h_step_11878 : eval₂ ψ (z l) (aux_sym_14 G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) aux_sym_3952
  obtain ⟨s, hs⟩ := aux_sym_2804 _ h_step_11878 δ0 fun W a b => (aux_iff_lem_253 h_step_16186 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (aux_sym_3952 j)) (aux_lem_29649.2 ⟨δ0, a _ h_step_11878, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (aux_sym_1289 l j)⟩) hs
  obtain ⟨t, ht⟩ := aux_sym_6445.aux_lem_114 (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (aux_sym_6534 l _ _ (hm ι κ)).1 s) h_step_2746) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := aux_sym_6613 ψ (aux_sym_7014 l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := aux_sym_4865 l f ((aux_sym_6534 l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [aux_iff_lem_253 h_step_16186 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem h_step_16903 s) (h_step_25727 t)
end aux_sym_7646.B
