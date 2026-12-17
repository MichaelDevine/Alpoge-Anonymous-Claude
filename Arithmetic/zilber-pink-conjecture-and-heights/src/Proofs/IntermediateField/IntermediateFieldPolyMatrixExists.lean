import Proofs.IntermediateField.IntermediateFieldPadicPolyLe
import Proofs.IntermediateField.IntermediateFieldPadicPoly2
import Proofs.Matrix.MatrixDetTraceDefs5
import Proofs.Finset.ExpLogFinset14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix aux_sym_6671.L aux_sym_6671.LT.A Polynomial IntermediateField aux_sym_4729.W
variable {D : AuxStruct54}
theorem _root_.aux_sym_4729.W.complex_exists_lem_9 (h : AuxNs3581 D) : ∃ Z, aux_sym_6445 D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, aux_sym_4960, r2⟩ := h
  have t := aux_sym_9805 P
  have h_step_4574 : ∀ i j, A i j = A j i := fun i j => congrFun₂ aux_sym_4960 j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, aux_sym_6643, p⟩ := P.aux_sym_1814.1.pos
    refine absurd ((P.aux_sym_1814.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_step_4574 j i] at this
    have : A i j ≤ -2 := by have := P.aux_sym_1814.1.neg i j d; have := n i j d; omega
    nlinarith [aux_sym_6643 i, aux_sym_6643 j]
  obtain ⟨θ, h_step_28617, -, h_step_41897, pl, T, T1, aux_sym_1183⟩ := aux_sym_734 cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : aux_sym_3583 D.n ℂ →+ aux_sym_3583 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ aux_sym_5737 D.L P.e P.f, ∀ y ∈ aux_sym_5737 D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.aux_sym_1126 F (fun p => n (aux_sym_1183 _ m _ m' (p θ h_step_28617 h_step_41897)).symm) a b, aux_eq_lem_8101]
  have aux_sym_1168 := aux_decl_808 t d a (h_step_4574 j i ▸ a)
  generalize aux_sym_5944 : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at aux_sym_1168
  have mZ : ∀ p q, Z p q ∈ aux_sym_5737 D.L P.e P.f ∧ AuxStruct101 E (Z p q) := aux_sym_5944 ▸ aux_lem_17063 (fun x => x ∈ aux_sym_5737 D.L P.e P.f ∧ AuxStruct101 E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨aux_mem_lem_1976 i, t.aux_sym_5495 i⟩ ⟨aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1976 j), (t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_5495 j)⟩ ⟨aux_mem_lem_1644 i, t.aux_sym_2417 i⟩ ⟨aux_mem_lem_1976 j, t.aux_sym_5495 j⟩
    ⟨aux_mem_lem_252 (aux_mem_lem_1644 j) (aux_mem_lem_1644 i), (t.aux_sym_2417 j).aux_sym_1028 (t.aux_sym_2417 i)⟩ ⟨aux_mem_lem_1644 j, t.aux_sym_2417 j⟩
  suffices H : aux_sym_6445 D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨aux_sym_1168.map Φ (P := (· ∈ aux_sym_5737 D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨aux_mem_lem_252 a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst aux_sym_5944; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [aux_sym_144]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine mem_of_submodule_complex_lem_4 t P.aux_sym_1814.1 h_step_4574 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, aux_eq_lem_8101]; exact id' _ m _
    · rw [← t.aux_decl_116, Submodule.mem_comap, ← one σ m _ (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) _ (aux_mem_lem_1976 i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (aux_lem_3956.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).aux_sym_105 cm
  · rw [(t.aux_sym_5495 k).congr h]; exact (al σ m k).1
  · rw [(t.aux_sym_5495 k).conj h, (t.aux_sym_5495 k).aux_sym_2220 cm, t.aux_sym_3644]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.aux_sym_4729.W.complex_iff_lem_16 {Z} : aux_sym_6445 D (K := ℂ) Z ↔ AuxNs297 (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : aux_sym_5046 D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := matrix_iff_of_submodule_lem_2 W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end aux_sym_6671.aux_sym_10278.M
namespace aux_sym_4729.W
open aux_sym_6671 aux_sym_6671.aux_sym_10278.M K Polynomial IntermediateField
variable {D : AuxStruct54} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem complex_lem_363 (aux_sym_3597 : auxDef_12621) (b : aux_sym_6058 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    aux_sym_7604 (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => aux_sym_6445 D p.2 := by
  have := aux_sym_3597.aux_sym_10768 b
  have : aux_sym_2733 (aux_sym_10768 b) D.n 0 := ⟨l⟩
  have : ∀ i, aux_sym_8737 ℂ (aux_sym_10768 b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (aux_sym_8737.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [complex_iff_lem_16, aux_sym_10278.M.AuxNs297, ad]
  exact aux_sym_10488 (aux_sym_10768 b) 40
theorem aux_le_lem_10664 (R : ℕ) : aux_sym_8738 ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [aux_sym_8738, aux_sym_390]
  exact N.aux_sym_2349 _
theorem prime_le_lem_3 (aux_sym_3597 : auxDef_12621) (wi : auxDef_5996) (aux_sym_638 : complexDef_149) (fl : auxDef_9620) (li : ringHomComplexNormDef) (b : aux_sym_6058 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : aux_sym_10278.AuxNs3581 D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, aux_sym_6445 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := complex_exists_lem_9 h
  have : aux_sym_2733 (aux_sym_10768 b) D.n 0 := ⟨l⟩
  have c : aux_decl_368 ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := aux_sym_5 (aux_sym_10768 b) _ 40
  have c0 : ∀ x, aux_decl_368 ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have aux_sym_8407 : aux_sym_6058 (A 40 R) := b.trans (P.aux_le_lem_2368 _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ aux_sym_8407 (c0 _) c _ (complex_lem_363 aux_sym_3597 b l hc) () () Z h).1
  replace u := aux_sym_638.1 _ _ _ (aux_sym_8407.trans (P.aux_le_lem_2368 2 _)) (c0 _) (c.trans (P.aux_le_lem_2368 2 _)) () Z nofun u
  have aux_sym_6691 : aux_sym_6058 (A 1 (A 2 (A 40 R))) := (aux_sym_8407.trans (P.aux_le_lem_2368 _ _)).trans (P.aux_le_lem_2368 _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u aux_sym_6691
  obtain ⟨-, -, ζ, ⟨Q, q0, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩, i, e, -⟩ := fl R' (.range (AuxNs165.e (K := ℂ) Z)) aux_sym_6691 (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i aux_sym_4257
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := aux_sym_240 i ((natDegree_le_of_dvd d q0).trans aux_sym_1323) fun z m =>
    (li _ z ⟨Q, q0, aux_sym_1323, aux_sym_1492, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.aux_le_lem_2368 1 _).trans_lt r1
  refine ⟨r, r2.trans (aux_le_lem_10664 _), ‹_›, (P.aux_sym_105 aux_sym_6691).trans r1.le, _, (aux_sym_6445.aux_decl_44 (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => aux_sym_3266 ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end aux_sym_4729.W
