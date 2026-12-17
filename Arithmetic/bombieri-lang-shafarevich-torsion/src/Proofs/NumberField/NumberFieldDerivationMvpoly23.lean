import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixDet66
import Proofs.Derivation.DerivationMvpolyMatrixMem2
import Proofs.NumberField.NumberFieldMvpolyPolyLe3
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module aux_sym_4033 aux_sym_4033.aux_sym_7037
open Fintype (card)
namespace aux_sym_7646.E
namespace aux_sym_9345
open AuxNs2217 (aux_sym_120 aux_sym_178 aux_sym_5955)
attribute [local irreducible] finsetSumDef_19
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → aux_sym_384 s N → Fin (d + 1))
def aux_sym_8253 (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : aux_sym_6570 s N A)
def aux_sym_341 : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (aux_sym_5955 F r)
def aux_decl_381 := aux_sym_178 c fun t => aux_sym_120 F fun q => ((ζ t q : ℕ) : A)
theorem aux_lem_221 (ψ : A →+* B) : aux_sym_341 ζ (map ψ F) = (aux_sym_341 ζ F).map ψ ∧ ∀ n, aux_sym_7111 (aux_decl_381 c ζ (map ψ F)) n e = (aux_sym_7111 (aux_decl_381 c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, aux_sym_341, aux_sym_341, Matrix.of_apply, Matrix.of_apply, ← AuxNs2217.eval_eq_lem_15, z]
  · simp only [Matrix.map_apply, aux_sym_7111, Matrix.of_apply, aux_decl_381, ← coeff_map, map_mul, map_monomial, map_one, AuxNs2217.aux_sym_9171, AuxNs2217.aux_eq_lem_4223, z]
variable {F}
theorem hom (o : AuxStruct3) (h : auxDef_4469 d F) (j) : (aux_decl_381 c ζ F j).IsHomogeneous (aux_sym_8253 c d j) := by
  have a : ∀ z, (aux_sym_120 F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.aux_sym_6351 s N d).2 A F h).1 β)) (AuxNs2217.aux_sym_1349 h z))
  obtain j | j := j
  · rw [aux_decl_381, aux_sym_178, aux_sym_8253, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [aux_decl_381, aux_sym_178, aux_sym_8253, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : aux_sym_6570 s N k} (aux_sym_8744 : aux_sym_6503) (aux_sym_6786 : ζ.Surjective) (aux_sym_1305 : (d.factorial : k) ≠ 0) (h : auxDef_4469 d F)
include aux_sym_8744 aux_sym_6786 aux_sym_1305 h
theorem aux_sym_10529 {I : _} (n : (aux_decl_537 I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, aux_sym_341 ζ F r t * y r = 0) : y = 0 := by
  have e : mvpolyMatrixSumDef_6 (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * aux_sym_5955 F r := by
    simp only [mvpolyMatrixSumDef_6, aux_sym_5955, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (aux_sym_8744 s N d k _ aux_sym_1305 (aux_sym_3079 h (.of fun i j => y (i, j)))).1 (aux_sym_6786.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (aux_sym_7296.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem aux_sym_8437 (r : AuxNs257 c (aux_sym_6351 d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ aux_sym_7508 (gen (aux_decl_381 c ζ F)) φ x := fun o => by
  have a : ∀ β, aux_sym_6351 d F β ∈ Submodule.span k (Set.range fun t => aux_sym_120 F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (aux_sym_6786.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [aux_sym_2944, aux_sym_120]⟩)) ((aux_sym_8744 s N d k F aux_sym_1305 h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, aux_decl_381 c ζ F j ∈ gen (aux_decl_381 c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (aux_decl_381 c ζ F)) hf)⟩
  have := AuxNs2217.det_lem_55 (gen (aux_decl_381 c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (aux_sym_120 F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem aux_sym_10243 {K : Type} [Field K] {F : aux_sym_6570 s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : aux_sym_2678 b T u F) (u1 : 1 ≤ u) (a1 : card (aux_sym_384 s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (aux_sym_6438 : d ≤ u) (aux_sym_6135 : s + 1 ≤ u) (aux_sym_1912 : e ≤ u) : (∀ r j, aux_sym_10453 b T (24 * u ^ 4) (aux_sym_341 ζ F r j)) ∧ ∀ α p, aux_sym_10453 b T (24 * u ^ 4) (aux_sym_7111 (aux_decl_381 c ζ F) (fun j => e - aux_sym_8253 c d j) e α p) := by
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_decl_340 u1 a1 a2 a3
  have z : ∀ j q, aux_sym_10453 b T u ((ζ j q : ℕ) : K) := fun j q => aux_sym_10453.aux_sym_121 t ((ζ j q).is_le.trans aux_sym_6438)
  have l := fun j => h.aux_sym_60 t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [aux_sym_2678.X t _ u1, aux_sym_2678.aux_sym_176 (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, aux_sym_2678 b T (11 * u ^ 4) (aux_decl_381 c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (aux_sym_2678.det t fun i m => (l (j.1 i)).aux_sym_1508 t (j.2 m)).up t aux_sym_838⟩
  exact ⟨fun r j => ((aux_sym_2678.aux_sym_39 t (m := u) (((Fintype.card_fin _).trans_le aux_sym_6135).trans Nat.lt_two_pow_self.le) fun i => (aux_sym_2678.X t _ u1).mul (h.aux_sym_1508 t _)).ev t (z j)).up t aux_sym_2364,
    fun α p => (((aux_sym_2678.aux_sym_176 (k := u) (fun v => (aux_le_lem_10334 p.2 v).trans ((Nat.sub_le _ _).trans aux_sym_1912)) (aux_sym_10453.aux_sym_62 t)).mul (l' p.1)).aux_decl_138 t _).up t (by omega)⟩
theorem aux_decl_406 (k : computableDef_20) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end aux_sym_9345
open aux_sym_9345 in
theorem aux_lem_16864 : AuxStruct3 → AuxStruct338 → ringHomDef_69 → numberFieldMatrixDetDef_24 → aux_sym_6503 → auxDef_1232 := by
  rintro o aux_sym_8995 ⟨f, hf, aux_sym_490⟩ ⟨g, hg, aux_sym_9323⟩ aux_sym_8744
  obtain ⟨C₀, hC, k⟩ := aux_decl_406 aux_sym_8995.fld_1204 hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ aux_sym_3431 M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (aux_sym_384 s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (aux_sym_384 s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have aux_sym_5719 : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have aux_sym_3314 : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), aux_sym_8253 c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have h_step_35123 : ∀ x ≤ e, card (aux_sym_5412 N x) ≤ p := fun x a => (aux_sym_1184 _ fun α h => aux_le_lem_10334 ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have h_step_5270 : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (aux_sym_7296.sum_iff_lem_25.1 (aux_sym_3431.aux_sym_3079 h) v.1)
  have h_step_12548 := (aux_sym_1184 _ h_step_5270).trans v2
  have aux_sym_3055 : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have aux_sym_2416 : card (aux_sym_5412 N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), aux_sym_5412 N (e - aux_sym_8253 c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((h_step_35123 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h_step_35123 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := aux_sym_384 s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, aux_sym_6786⟩ : ∃ ζ : Fin e → aux_sym_384 s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, aux_sym_3389, aux_sym_1120, ex⟩ := aux_sym_363 (u := u) H1 (by omega) (by omega) (fun α h v => (h_step_5270 α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := aux_sym_10243 c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : aux_sym_6570 s N O), map O.subtype F₀ = F → auxDef_4469 d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ aux_sym_3431.aux_sym_3079 :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have aux_sym_1090 := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := aux_sym_9323 m _ _ K (aux_sym_341 ζ F) _ _ aux_sym_3055 aux_sym_1090 T1 (fun i j => (s1 i j).size aux_sym_3389 aux_sym_1120) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (aux_lem_221 c ζ F₀ _).1]
    refine aux_sym_90 O _ ?_
    rw [← (aux_lem_221 c ζ F₀ _).1]
    refine aux_sym_10529 ζ aux_sym_8744 aux_sym_6786 (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.aux_sym_6299 s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := aux_sym_9323 m _ _ K (aux_sym_7111 (aux_decl_381 c ζ F) (fun j => e - aux_sym_8253 c d j) e) _ _ aux_sym_2416 aux_sym_1090 T1 (fun i j => (s2 i j).size aux_sym_3389 aux_sym_1120) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (aux_lem_221 c ζ F₀ _).2]
    refine aux_sym_90 O _ ?_
    rw [← (aux_lem_221 c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.aux_sym_6351 s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show aux_sym_10091 (IsLocalRing.residue O) (aux_sym_6351 d F₀) = aux_sym_6351 d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [aux_sym_10091, hτ, coeff_map, coeff_map, hτ]] at rk
    exact aux_sym_3014 _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (aux_sym_490 _ N (by omega) _ _ _ _ (fun j => ⟨hm j, aux_sym_3314 j⟩) (aux_sym_8437 c ζ aux_sym_8744 aux_sym_6786 (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (aux_sym_1403.1 α.2))) e (isHomogeneous_monomial _ (aux_sym_1403.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_6499 (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans aux_sym_3055) (le_self_add.trans aux_sym_3055)
      have aux_sym_9368 := Nat.mul_le_mul (le_add_self.trans aux_sym_2416) (le_self_add.trans aux_sym_2416)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => aux_sym_2778 (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (aux_sym_2778 (.inl (.inr (ζ t q)))), fun r => .inr (aux_sym_2778 (.inr (.inl (t, r))))⟩, AuxNs2217.aux_iff_lem_20.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(aux_sym_7115 _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (aux_decl_38 _ γ).imp_right fun ⟨β, q⟩ => q ▸ aux_sym_2778 (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (aux_sym_3958 _ _ (fun j => ⟨hom c ζ o aux_sym_3431.aux_sym_3079 j,
        Nat.sub_add_cancel ((aux_sym_3314 j).trans (by omega))⟩) e2 ⟨.single l e, aux_sym_1403.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, aux_sym_341, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have aux_sym_10825 := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have aux_sym_8878 := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have aux_sym_2249 := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ aux_sym_2926 (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (aux_sym_8995.aux_sym_9467 0 0 _ 0 _ _ 0 R aux_sym_10825).2.2.2.2.1
    rw [aux_sym_2926, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have aux_sym_1247 := (((aux_sym_8995.aux_sym_9467 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((aux_sym_8995.aux_sym_9467 (g m) _ _ _ 1 _ 0 R aux_sym_10825).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((aux_sym_8995.aux_sym_9467 _ C' _ _ 0 _ _ R aux_sym_10825).2.2.1 (by omega) le_rfl le_rfl)
  have aux_sym_2187 := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (aux_sym_8995.aux_sym_9467 (g m) 0 _ 0 0 _ 0 R G2).1).trans aux_sym_1247
  have aux_sym_3490 := (aux_decl_340 (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have aux_sym_4826 : ∀ j ≤ d, AuxNs32 (aux_sym_2926 C' (finrank ℚ K) (H * D)) (j : K) ∧ aux_sym_10349 (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨aux_sym_1183.mono ((aux_sym_10453.aux_sym_121 t (by omega)).size aux_sym_3389 aux_sym_1120) aux_sym_2187, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact aux_sym_4826 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨aux_sym_1183.mono (sF α) (aux_sym_8878.trans (aux_sym_8995.aux_sym_9467 C' 0 _ 0 0 _ 0 R aux_sym_10825).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact aux_sym_4826 j j.is_le
  · exact ⟨aux_sym_1183.mono (r1 _ _).1 aux_sym_1247, (r1 _ _).2⟩
  · exact ⟨aux_sym_1183.mono (r2 _ _).1 aux_sym_1247, (r2 _ _).2⟩
end aux_sym_7646.E
