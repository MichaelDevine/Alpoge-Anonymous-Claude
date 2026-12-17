import Proofs.General.AuxDefs10
import Proofs.Derivation.DerivationMvpolyMatrix12
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq16
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly11
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists
import Proofs.Derivation.DerivationMvpolyMatrixMem5
import Proofs.Derivation.DerivationMvpolyMatrixEq12

set_option autoImplicit false
namespace aux_sym_7646.D
open MvPolynomial hiding funext
open IsLocalRing aux_sym_7646.B aux_sym_7646.B.aux_sym_6445 AuxNs5267.aux_sym_2504.J
theorem aux_lem_10899 : AuxStruct94 → auxDef_193 → auxDef_210 → derivationDef_112 := by
  intro o aux_sym_1771 pr N n d a b K _ _ O I m aux_sym_10448 R _ _ x V y D aux_sym_5926 ⟨hV, v3, aux_sym_5719⟩ aux_sym_4243
  obtain ⟨-, -, aux_sym_10766, e₀, cn⟩ := aux_sym_1771 N n d a b K O I m aux_sym_10448
  have nN : n + 1 ≤ N := ((o.aux_sym_8186 N n O _).2 aux_sym_10448).2.2 inferInstance
  have aux_sym_6346 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have h_step_13270 : aux_decl_279 I = I := le_antisymm (W.AuxNs5389.aux_decl_50 m).2 (AuxNs76.aux_le_lem_7113 I)
  obtain ⟨ψ, hψ, aux_sym_398⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have aux_sym_5952 : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (aux_sym_1183.aux_decl_427 O.subtype k f ▸ ((o.aux_sym_8186 N n K I).1 d a b m).2.1 _ h k)
  have aux_sym_6957 : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (aux_sym_398 x f).symm.trans ((aux_sym_5926.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => aux_sym_10766 l (AuxNs76.aux_le_lem_7113 _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((aux_sym_5926.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have aux_sym_9475 : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.aux_sym_5737.of_ring_hom_eval_lem_2 aux_sym_10448.smooth
  simp only [aux_sym_398] at v3 aux_sym_5719
  generalize I.comap (map O.subtype) = J at v3 aux_sym_5719 aux_sym_6346 aux_sym_5952 aux_sym_6957 can cn
  have aux_sym_5409 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, aux_sym_7508 J (φ.comp (residue O)) w → ∀ f ∈ aux_sym_2069 J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((AuxNs76.iff_of_ideal_ring_hom_lem_4 _ φ w).2 ((AuxNs76.aux_lem_5924 _ J φ w).2 h)).2 _ q)
  generalize aux_sym_2069 J = P at v3 aux_sym_5719 cn aux_sym_5409
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have aux_sym_1504 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, aux_sym_1289, aux_sym_9445⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have aux_sym_7014 : ∀ l, z l l = 1 := fun l => (aux_sym_1289 l l).trans (div_self (x0 l))
  have aux_sym_10622 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← aux_sym_9445, aux_sym_1183.aux_sym_43 ψ _ _ h, inv_pow, div_eq_inv_mul]
  have aux_sym_8928 : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [aux_sym_10622 l _ _ h, aux_sym_6957 f q k h, zero_div]
  have aux_sym_6534 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [aux_sym_10622 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : aux_sym_123 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (aux_sym_6534 l f k h).1).eq_of_not_lt (mt (aux_sym_6534 l f k h).2.1 a)
  have h_step_9564 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (aux_sym_6534 l (X j) 1 (isHomogeneous_X _ j)).1
  have h_step_34364 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (aux_sym_6534 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have aux_sym_3314 : ∀ l (w : R), ∃ (c : K) (f g : aux_sym_123 N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, e⟩ := aux_sym_5719 w
    exact ⟨c, f, g, v1 l f s aux_sym_8407 aux_sym_5404, v1 l g s aux_sym_6691 aux_sym_9087, by
      rw [aux_sym_10622 l f s aux_sym_8407, aux_sym_10622 l g s aux_sym_6691, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have aux_sym_7565 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → aux_sym_123 N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (aux_sym_14 F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (aux_sym_14 F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := aux_sym_6445.aux_sym_7269 U x0
    simp only [← aux_sym_1289] at hl
    obtain ⟨φ, w, -, b, e⟩ := aux_sym_7063 ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (aux_sym_7014 l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : aux_sym_123 N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := aux_sym_1183.all aux_sym_5952 (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (aux_lem_29649.1 (un f s r t)).1 (aux_sym_8928 l₀ f q s r)
    obtain ⟨l, aux_sym_7933⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := aux_sym_1183.aux_sym_7565 o.fld_2260 o.gen _ aux_sym_5952 can x' l aux_sym_7933 on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have aux_sym_5578 : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, aux_sym_1289, aux_sym_1289, aux_sym_1289, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (aux_sym_5409 k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [aux_sym_5578]
      exact mul_mem (aux_lem_29649.1 u1).2.2 (hl j)
    · rw [aux_sym_5578, aux_sym_1183.aux_sym_43 ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have aux_sym_6388 : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → aux_sym_123 N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (aux_sym_14 F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (aux_sym_7980 D u) ≤ V.valuation (aux_sym_7980 D fun k => z l (S k)) := fun l S F κ aux_sym_1305 a r u hu => aux_sym_6445.bound D fun i => by
    have k := eval_mem_of_mvpoly_matrix_lem D ψ h_step_34364 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (h_step_9564 l) F κ aux_sym_1305 a
      (M := Submodule.span V (Set.range fun k => aux_sym_6445.aux_sym_3308 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, aux_sym_7014, show aux_sym_6445.aux_sym_3308 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, aux_sym_8407, aux_sym_6691, e⟩ := aux_sym_3314 l (u i)
    have h_step_42461 : c ∈ O := aux_sym_9475 c (aux_sym_1183.aux_sym_2745 (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, aux_sym_8407, aux_sym_6691, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, h_step_42461⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, h_step_42461⟩]
    exact aux_sym_10745 D (a := ⟨_, mul_mem (h_step_34364 _) (aux_lem_29649.1 aux_sym_8407).2.1⟩) (b := ⟨_, (aux_lem_29649.1 aux_sym_6691).2.1⟩) (aux_lem_29649.1 aux_sym_6691).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, aux_sym_6518, f₀, -, -, u₀, r₀⟩ := aux_sym_7565 V h_step_34364
  have c₀ := aux_sym_6388 l₀ S₀ F₀ aux_sym_6518 (fun j => aux_sym_8928 _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := aux_sym_1183.matrix_det_ne_zero_of_alg_hom_lem (V := V) D (fun w => by
    obtain ⟨c, f, g, aux_sym_8407, aux_sym_6691, e⟩ := aux_sym_3314 l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, aux_sym_8407, aux_sym_6691, div_one]) aux_sym_4243.dual
  have aux_sym_9724 := nz u0 (c₀ u hu)
  refine ⟨_, aux_sym_9724, c₀, fun M g aux_sym_1573 le U hU => ?_⟩
  have h_step_45678 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, h_step_21575, aux_sym_5034, h_step_20920, r⟩ := aux_sym_7565 U h_step_45678
  refine ⟨fun k => z l (S k), fun k => h_step_21575 _, ?_⟩
  rw [one_mul]
  have h_step_34112 : aux_sym_9017.AuxStruct153 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ AuxNs5650.aux_decl_401 n) := by
    have := AuxNs5650.aux_sym_4243 (AuxNs5650.aux_decl_401 n) aux_sym_4243
    rwa [show y ∘ AuxNs5650.aux_decl_401 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (aux_sym_14 F id κ)) = 1 →
      W.valuation g ≤ W.valuation (aux_sym_7980 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← aux_sym_9445] at e
    simp only [aux_sym_1289] at b ⊢
    exact (o.fld_2723 N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨aux_sym_1504, fun j => aux_sym_6957 _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_34112
      (AuxNs5650.aux_sym_1573 (AuxNs5650.aux_decl_401 n) aux_sym_1573) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, h_step_16903⟩ := aux_lem_29649.1 aux_sym_5034
  have le' := aux_sym_6388 l S F κ (fun j => aux_sym_8928 _ _ (f1 j).1 _ (f1 j).2) h_step_20920 r _ fun k => h_step_9564 l₀ (S₀ k)
  have h_step_16186 := nz aux_sym_9724 le'
  have h_step_2746 := (aux_iff_lem_253 h_step_16186 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := aux_sym_1183.aux_sym_1281 O.subtype aux_sym_5952
  have aux_sym_1876 : AuxNs4317 (aux_sym_10091 O.subtype G) x := ⟨aux_sym_1504, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg aux_decl_279 aux_sym_6346).trans h_step_13270)) f).trans (aux_sym_5926.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := IntermediateFieldDerivationNs63.aux_sym_4111 (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have aux_sym_1795 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.aux_sym_2012 N _ d₁ K R _ (aux_sym_10091 O.subtype G) x l (fun j => (g1 j).2.map _)
    (aux_sym_1183.aux_lem_163 o.gen o.aux_sym_9916 (fun j => (g1 j).2.map _) (aux_sym_1183.aux_decl_336 _ can g2) aux_sym_1876) aux_sym_1876 (x0 l)
  have aux_sym_6050 := o.fld_2570 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have aux_sym_3952 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (aux_sym_1289 l j).symm⟩
  have h_step_11878 : eval₂ ψ (z l) (aux_sym_14 F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) aux_sym_3952
  obtain ⟨s, hs⟩ := aux_sym_2804 _ h_step_11878 δ0 fun W a b => (aux_iff_lem_253 h_step_16186 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (aux_sym_3952 j)) (aux_lem_29649.2 ⟨δ0, a _ h_step_11878, b⟩))
  have sV := mul_mem (pow_mem (aux_lem_29649.1 h_step_20920).2.1 s) h_step_2746
  rw [aux_iff_lem_253 h_step_16186 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem h_step_16903 s) ?_
  rw [← funext (aux_sym_1289 l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, aux_sym_3939, e⟩ := aux_sym_6613 (algebraMap K R) (aux_sym_7014 l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, aux_sym_7014, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have h_step_28379 := (isHomogeneous_X_pow l e₀).mul aux_sym_3939
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV h_step_28379 ⊢
  have aux_sym_8230 : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← aux_sym_9445, aeval_def, aux_sym_1183.aux_sym_43 _ _ _ h, ← aeval_def, (aux_sym_5926.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [aux_sym_8230 f' q h_step_28379]
    exact zero_mem _
  obtain ⟨c, f₁, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := cn f' _ (Nat.le_add_right _ _) h_step_28379 q
  have e2 := aux_sym_8230 _ aux_sym_5404 (h_step_28379.sub ((aux_sym_8407.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, aux_sym_398, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (aux_sym_9475 c (aux_sym_1183.aux_sym_2745 (v1 l f₁ _ aux_sym_8407 aux_sym_6691) sV))) (eval₂_mem (fun _ _ => h_step_45678 _) h_step_21575)
end aux_sym_7646.D
