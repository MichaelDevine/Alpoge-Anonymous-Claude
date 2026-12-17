import Proofs.Derivation.DerivationMvpolyPoly21
import Proofs.Derivation.DerivationMvpolyMatrix12
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationIff2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq16
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly11
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem

set_option autoImplicit false
namespace aux_sym_7646.G
open MvPolynomial hiding funext
open aux_sym_7646.B.aux_sym_6445 AuxNs5267.aux_sym_2504.J aux_sym_7646.GeneralTypeCaseInternal
namespace aux_sym_5670
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem aux_sym_2804 (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (aux_lem_29649.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem aux_sym_43 {x : Fin N → R} (l : Fin N) {f : aux_sym_123 N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, IntermediateFieldDerivationNs63.aux_sym_43 _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ aux_sym_141 K x O) :
    ∃ f g : aux_sym_123 N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, aux_sym_3129, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [aux_sym_43 l hf, aux_sym_43 l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := aux_lem_29649.2 ⟨div_ne_zero aux_sym_3129 x0, m l', by rw [inv_div]; exact m' l⟩
  rw [aux_sym_43 l hg, ← div_mul_div_cancel₀ (pow_ne_zero k aux_sym_3129), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem aux_sym_6388 {c : ℕ} {J : Type} {G : J → aux_sym_123 N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (aux_sym_7014 : z l = 1) (h_step_856 : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (h_step_9564 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (aux_sym_14 G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : aux_sym_123 N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (aux_sym_7980 D u) ≤ V.valuation (aux_sym_7980 D fun k => z (S k)) := bound D fun i => by
  have k := eval_mem_of_mvpoly_matrix_lem D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) h_step_9564 (fun i => G (ι i)) κ (fun i => h_step_856 _) δ
    (M := Submodule.span V (Set.range fun k => aux_sym_3308 D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, aux_sym_7014, show aux_sym_3308 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : aux_sym_123 N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) h_step_9564
  rw [e]
  exact aux_sym_10745 D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (aux_lem_29649.1 b).2.2 (k f) (k g)
theorem aux_sym_1573 {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.AuxNs315 D m g) : aux_sym_9017.AuxStruct77 D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end aux_sym_5670
open aux_sym_5670 in
theorem aux_lem_1592 : AuxStruct148 → AuxNs3464 → auxDef_8023 := by
  intro o aux_sym_5243 N n K R _ _ _ _ x y D O ⟨d, I, aux_sym_10448, cut, aux_sym_5926⟩ aux_sym_4243 hO
  have m₀ : AuxNs6188 n d 0 0 I := ⟨cut, aux_sym_10448.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (aux_sym_10448.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.AuxNs1971.aux_sym_425 I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨h_step_13270, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.AuxNs1971.alg_hom_eq_lem_29 o.toAuxStruct94.toAlgHomStruct.toAuxStruct3.toAuxStruct206.toAuxStruct246 o.aux_sym_9916 m₀ g1 fun f p => B.AuxNs1971.aux_sym_4680 ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.aux_sym_8186 N n K _).2 aux_sym_10448).2.2 inferInstance
  have aux_sym_1504 : x ≠ 0 := fun z => (aux_sym_7646.W.AuxNs6006.aux_lem_27953 o.sat m₀).2.2 ⟨0, by omega⟩
    ((aux_sym_5926.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, aux_sym_7654⟩, h4⟩ := aux_sym_5243 N K R x O aux_sym_1504 hO
  have aux_sym_3952 := (h4 l x0).1 aux_sym_7654
  have aux_sym_8287 : ∀ a, a ∈ aux_sym_141 K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have aux_sym_5889 : ∀ j, aeval x (G j) = 0 := fun j => (aux_sym_5926.1 _ _ (hd j)).1 (g1 j).1
  have aux_sym_7014 : (fun j => x j / x l) l = 1 := div_self x0
  have h_step_856 : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [aux_sym_43 l (hd j), aux_sym_5889, zero_div]
  obtain ⟨S, ι, κ, aux_sym_8300, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (aux_sym_14 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := aux_sym_7063 (algebraMap K R) hO aux_sym_7654
    obtain ⟨S, ι, κ, -, u, r⟩ := o.fld_2260 N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans aux_sym_7014)) fun j => Subtype.ext ((e _).trans (h_step_856 j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := IntermediateFieldDerivationNs63.aux_sym_4111 (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have aux_sym_1795 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.aux_sym_2012 N _ d K R _ G x l hd sc'
    ⟨aux_sym_1504, fun f k h => (SetLike.ext_iff.1 h_step_13270 f).trans (aux_sym_5926.1 f k h)⟩ x0
  have aux_sym_6050 := o.fld_2570 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have aux_sym_7235 : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : aux_sym_123 N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 aux_sym_3952)
  have aux_sym_1545 : ∀ a : R, (∀ O' : ValuationSubring R, aux_sym_141 K x O ⊆ O' → a ∈ O') → a ∈ aux_sym_141 K x O := fun a h => by
    obtain ⟨a, aux_sym_9440, s, ms, u, rfl⟩ := aux_sym_5670.aux_sym_2804 (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 aux_sym_7654 m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((aux_sym_7235 _).2 ⟨f, rfl⟩)).1 ((hW _ ((aux_sym_7235 _).2 ⟨g, rfl⟩)).2 u)
    exact (aux_sym_8287 _).2 (mul_mem (AB aux_sym_9440) ((dom s (AB ms)).2 u))
  have δ0 := (aux_lem_29649.1 aux_sym_8300).1
  have aux_sym_9724 : (aux_sym_7980 D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := aux_sym_6388 D aux_sym_7014 h_step_856 r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (aux_lem_29649.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, aux_sym_3389, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, aux_sym_2110⟩ := (aux_sym_7235 _).1 a.2
        obtain ⟨g, eg⟩ := (aux_sym_7235 _).1 b.2
        refine ⟨f, g, aux_lem_29649.2 ⟨fun z => nonZeroDivisors.ne_zero aux_sym_3389 (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [aux_sym_2110, eg]
        exact e.symm
    have aux_sym_7167 : aux_sym_7980 D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (aux_sym_4243.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, aux_sym_7167, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (aux_sym_8287 _).2 (aux_sym_3952 _), aux_sym_9724, fun u hu => aux_sym_6388 D aux_sym_7014 h_step_856 r O hO aux_sym_7654 aux_sym_8300 u fun i => rep x0 aux_sym_7654 (hu i)⟩,
    fun M g aux_sym_5923 => aux_sym_1545 _ fun W hW => (aux_iff_lem_253 aux_sym_9724 M).1 ?_⟩, aux_sym_1545⟩
  have aux_sym_7144 : ∀ a ∈ B, a ∈ W := fun a m => hW ((aux_sym_8287 a).2 m)
  have h_step_11878 := AB ((aux_sym_7235 _).2 ⟨aux_sym_14 G ι κ, rfl⟩)
  have h_step_22887 : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (aux_sym_14 G ι κ)) = 1 := aux_lem_29649.2 ⟨δ0, aux_sym_7144 _ h_step_11878, aux_sym_7144 _ ((dom _ h_step_11878).2 aux_sym_8300)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at h_step_22887
  have h_step_34112 : aux_sym_9017.AuxStruct153 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ AuxNs5650.aux_decl_401 n) := by
    have := AuxNs5650.aux_sym_4243 (AuxNs5650.aux_decl_401 n) aux_sym_4243
    rwa [show y ∘ AuxNs5650.aux_decl_401 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.fld_2723 N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨aux_sym_1504, aux_sym_5889⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (aux_sym_5926.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) h_step_34112 (AuxNs5650.aux_sym_1573 (AuxNs5650.aux_decl_401 n) (aux_sym_5670.aux_sym_1573 aux_sym_5923)) W
    (fun a => aux_sym_7144 _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => aux_sym_7144 _ (aux_sym_3952 j), h_step_22887⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end aux_sym_7646.G
