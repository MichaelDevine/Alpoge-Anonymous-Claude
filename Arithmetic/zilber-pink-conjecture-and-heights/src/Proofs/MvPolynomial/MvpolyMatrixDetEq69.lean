import Proofs.Derivation.DerivationMvpolyPolyEq39

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.C.AuxNs5729
open MvPolynomial hiding funext
open Matrix hiding map
open aux_sym_6671 aux_sym_6671.aux_sym_7961 aux_sym_6671.aux_sym_7961.P Fintype
open aux_sym_4702 (aux_sym_6157 aux_sym_4014)
open M (aux_sym_5458 aux_sym_67 aux_sym_7035)
open AuxNs924 (aux_sym_2248)
open scoped Classical
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem AuxNs334 (s : aux_sym_67 m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ aux_sym_4014 →ₐ[aux_sym_4014] T.R) = .span {P | AuxNs30 R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (aux_sym_6786 : ∀ j, aux_sym_5458 m b (u j)) (aux_sym_8367 : ∀ j, v j ∈ T.aux_sym_35 m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.aux_sym_176 c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, aux_sym_5458 m (A 15 b) (v j)) ∧ m.aux_sym_176 c ^ e = ∑ j, v j * u j := by
  choose U aux_sym_4540 aux_sym_9513 using aux_sym_6786
  choose V aux_sym_9435 using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le ((m.full _).1 (aux_sym_8367 j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← aux_eq_lem_481, aux_sym_9435, ← aux_sym_9513, w, sub_self]))
  obtain ⟨e, z, aux_sym_7014, aux_sym_619⟩ := aux_sym_1914 (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec aux_sym_4540 fun i => aux_sym_2248 (g i).2.1 l) (aux_lem_1128 s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, aux_sym_7014 _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← aux_eq_lem_481, Sum.elim_inl, Sum.elim_inr, ← aux_sym_9513, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) aux_sym_619
theorem aux_lem_19976 {a : AuxStruct245 m n} {f} (h : aux_sym_9773 R m a (aux_sym_5458 m R) f) (l : R ≤ b) : aux_sym_9773 b m a (aux_sym_5458 m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, aux_lem_11723 r l, t⟩
theorem det_eq_lem_41 (s : aux_sym_7035 m b) (aux_sym_10678 : N ≤ b) (a : AuxStruct245 m n) (h : a.AuxStruct101 x) {f : aux_sym_5046 N T.F} (o : ∀ i j, aux_sym_9773 b m a (aux_sym_5458 m b) (f i j)) : ∃ u,
    T.aux_sym_235 (b * N * (T.k * (T.n + 1) + 2)) u ∧ aux_sym_5458 m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := aux_lem_28972 s.1
  have : ∀ i j, ∃ Φ, T.aux_sym_235 (b * (T.k * (T.n + 1) + 2)) Φ ∧ aux_sym_5458 m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (aux_lem_29676 (c := algebraMap aux_sym_4014 T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (AuxNs4961.aux_sym_151 (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert aux_lem_9841 d (aux_lem_17781 (aux_lem_9841 (m.aux_sym_7014 _) (aux_lem_30051 a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le aux_sym_10678) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem aux_lem_28033 (c2 : aux_sym_2962.auxDef_8715) (el : aux_sym_2902.auxDef_7869) (aux_sym_4826 : AuxNs2474) (fs : auxDef_1194) (va : auxDef_663) (pt : auxDef_2992) (aux_sym_5495 : AuxNs1543) (ln : auxDef_7493) (fr : auxDef_9268) (ta : auxDef_8584) (hk : algHomSubringComplexDef)
    (gb : listDef_85) (kl : auxDef_12215) (g : AuxStruct114 F) (aux_sym_9531 : M.auxDef_4192 F) (aux_sym_6188 : M.complexDef_352 F) (aux_sym_5239 : auxDef_2796 F) (aux_sym_7167 : auxDef_1719 F) (aux_sym_4350 : auxDef_579 F) : algHomOptionSumDef (aux_sym_8270 F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q aux_sym_10448 sh aux_sym_3597 lR sq aux_sym_3836
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := aux_sym_5495 D K
  obtain ⟨ψ, aux_sym_3262⟩ := ln T D o C m is K μ
  have B := aux_sym_10448.2.1.1.1
  have n0 := aux_sym_10448.2.1.1.2.1
  have aux_sym_3759 : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => aux_decl_359 (n := s.m) (x := x) g aux_sym_9531 aux_sym_5239 aux_sym_6188 aux_sym_10448.2.1 a h
  have l1 : F R ≤ F^[8] R := J.aux_lem_28344 g (a := 1) (by decide) R
  have aux_sym_1247 : A 30 (F^[8] R) ≤ aux_sym_8270 F R := aux_sym_3388.aux_le_lem_3118 (k := 99) g R
  have aux_sym_2187 : A 4 R' ≤ aux_sym_8270 F R' := aux_sym_3388.aux_le_lem_3118 (i := 0) (k := 99) g R'
  have aux_sym_3490 : 3 * R ≤ F R := (AuxNs4961.up (AuxNs4961.aux_sym_255 B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 aux_sym_1247
  have aux_sym_1455 : 3 ≤ R := le_trans (by decide) B
  have aux_sym_5164 : aux_sym_7035 m b := ⟨aux_lem_8788 aux_sym_10448.2.1.1 (by omega), fun I => aux_lem_11723 (aux_sym_10448.2.1.2 I) (by omega)⟩
  have aux_sym_10256 : b ≤ R' := ((AuxNs4961.aux_sym_151 le_rfl).trans aux_sym_1247).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : AuxStruct28 o m H 𝒬 E₀, AuxStruct249 o ψ a.toAuxStruct8 a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      aux_sym_5458 m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, mvpolyFinsetCoeffDef_7 (aux_sym_8270 F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap aux_sym_4014 T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 aux_sym_6438 aux_sym_6135 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨aux_mem_lem_910 _, a1 x⟩
    refine ⟨r, fun i => a (x i), aux_sym_3262.cm, fun i j g π p => by
      simpa only [a3] using aux_sym_6142 aux_sym_4826 va pt hk aux_sym_3262 (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => aux_sym_6135 _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := AuxNs334 (aux_lem_8788 aux_sym_5164.1 (AuxNs4961.aux_sym_151 le_rfl)) (aux_sym_9531 T m R aux_sym_10448.2.1.1).1 (AuxNs4961.aux_sym_151 l1) (fun j => aux_sym_6438 (x j)) v1 k v2
    exact ⟨e, v, fun j => aux_lem_11723 (v1 j) ((AuxNs4961.up AuxNs4961.aux_eq_lem_6854.le).trans aux_sym_1247), v2⟩
  intro x
  obtain ⟨a₀, aux_sym_3354⟩ := ((va T).2.2 m s.m).1 (aux_sym_3597.1.trans o.can.2.symm) x
  obtain ⟨c, hc, aux_sym_5923⟩ := aux_sym_3262.co _ a₀
  obtain ⟨L, h_step_3384, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, h_step_31410, hs, h_step_41364, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L aux_sym_3262 hc aux_sym_5923 aux_sym_3354 hL s E₀ aux_sym_3597
  obtain ⟨τ, h_step_29505⟩ := ta D s l H ν 𝒬 E₀ sh.toAuxStruct242 aux_sym_3597 T o m K μ ψ a₀ c x L P₀ _ aux_sym_3262 aux_sym_5923 aux_sym_3354 hL h_step_31410 h_step_41364
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := kl D K μ _ c _ L P₀ _ _ h_step_41364
  choose G aux_sym_10825 G2 using fun u a (h : u.length ≤ 3) j => aux_sym_7167 T D o C m is R s E₀ K μ ψ a₀ c aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x, aux_sym_3354⟩ hc aux_sym_5923 u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have aux_sym_2249 := aux_sym_4350 T D o C m is R s E₀ K μ ψ a₀ c aux_sym_10448 aux_sym_3597 aux_sym_3262 ⟨x, aux_sym_3354⟩ hc aux_sym_5923 l H ν 𝒬 sh w β fun i => (hw i).1
  replace aux_sym_10825 : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((aux_sym_9261 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (aux_sym_10825 u a h j).trans (by rw [aux_decl_156, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at h_step_41364 h_step_29505 aux_sym_5336 aux_sym_10825 aux_sym_2249
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ : ∃ Z : aux_sym_5046 s.N T.F, Z.det ∈ L ∧ 𝓔 * ((aux_sym_9261 D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact aux_sym_5336⟩
  have aux_sym_7230 : ∀ u a h k, (P₀.aux_sym_3864 u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, aux_sym_10825, ← eq_of_ring_hom_list_lem_2 h_step_41364, vecMul_vecMul, vecMul_vecMul, aux_sym_619, vecMul_one]; rfl)
  let f : aux_sym_5046 s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have aux_sym_403 : f * Z = 1 := Matrix.ext fun i k => (aux_sym_7230 _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have aux_sym_6762 : ∀ i j, aux_sym_9773 b m a₀ (aux_sym_5458 m b) (f i j) := fun i j => aux_lem_19976 (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, aux_sym_403, det_one]
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := det_eq_lem_41 aux_sym_5164 (by omega) a₀ aux_sym_3354 aux_sym_6762
  replace aux_sym_10939 : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← aux_sym_10939, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, h_step_4692, aux_sym_4128⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, aux_sym_8594, aux_sym_6786, cs, aux_sym_874, r1, r2, h⟩ := ring pt aux_sym_5164 a₀ aux_sym_3354 h_step_4692 (by
      rw [aux_sym_6157.aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (aux_sym_4128 i p)))
    (((hL _).1 aux_sym_7014).elim fun _ v => right_ne_zero_of_mul ((aux_lem_585 v (aux_sym_10939.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ aux_sym_3354)))) u1 (AuxNs4961.aux_sym_255 aux_sym_5164.1.1 (j := 0) le_rfl (aux_sym_3759.trans (by omega : R ≤ b))) aux_sym_8753 (aux_sym_1247.trans lR)
    (by simp; omega) sq (fun z p => aux_sym_3836 z (AuxNs924.aux_sym_8505 p aux_sym_1247)) (du a₀ x aux_sym_3354)
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := h _ rfl
  have aux_sym_10678 : card (Fin s.N) ≤ b := by simp; omega
  have S := of_card_lem_23 (c := ringHomAlgHomDef_25 T) (ρ := υ) aux_sym_5164.1.1 (by simp; omega)
  have sZ : ∀ i j, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← aux_sym_403, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (aux_sym_755 _ aux_sym_10939)) (S.aux_decl_76 aux_sym_10678 (fun i j => aux_sym_7858 _ (aux_sym_6762 i j)) i j)
  have h_step_29777 : ∀ u a, u.length ≤ 3 → ∀ k, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 15 (P₀.aux_sym_3864 u a k) := fun u a h k =>
    (aux_sym_7230 u a h k).symm ▸ S.aux_decl_262 aux_sym_10678 (fun j => S.le (aux_sym_7858 _ (aux_lem_19976 (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨h_step_45140, sc⟩ := of_sum_lem_26 (S.aux_sym_254 L.subtype) (by omega) (a.hn.trans_le aux_sym_5164.1.2.2.2.1) h_step_31410 (fun i j y p t =>
    (congrArg (aux_sym_3623 b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) h_step_29777
    (fun b p q => Subtype.ext (ψ.injective (aux_sym_5555 b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := aux_sym_2249 Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (mvpoly_eval_le_of_matrix_lem _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = aux_sym_6682 (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, mvpoly_eq_of_matrix_ring_hom_lem_2, RingHom.comp_id, ← eq_of_ring_hom_lem_52 ψ, v, ← aux_eq_lem_12757, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), aux_eq_lem_12757,
        ← h_step_29505 Q p, ← aux_eq_lem_12757, aux_sym_619, aux_eq_lem_3015])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (mvpoly_eval_le_of_matrix_lem _ _ W)).trans d,
      fun e => (congrArg (aux_sym_3623 b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (coeff_eval_of_mvpoly_lem aux_sym_5164.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_2249 Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (aux_sym_7858 _ (aux_lem_19976 aux_sym_2778 l1))
  have st : ∀ i, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have h_step_1658 : ∀ i, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 30 (P₀.h i) := fun i => (S.aux_sym_254 L.subtype).aux_sym_2814 ((hw i).2.2.imp_right .inr)
  obtain ⟨aux_sym_8806, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x aux_sym_8594).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := exists_of_ring_hom_coeff_lem (P := { P₀ with τ := τ }) ⟨h_step_31410.1, h_step_31410.2, h_step_31410.3, h_step_31410.4, h_step_31410.5, h_step_31410.6, h_step_31410.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (h_step_29777 [] i (by simp) j)), fun k => mem (S.le (h_step_45140 i j k))⟩⟩)
    (fun i => ⟨mem (h_step_1658 i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : AuxStruct249 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, aux_sym_5923,
    (aux_lem_21738 (φ := ψ.comp L.subtype) up ⟨h_step_41364.1, h_step_41364.2⟩ :)⟩
  have aux_sym_8983 : AuxNs2181 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_step_29505 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← eq_of_ring_hom_lem_52 (ψ.comp L.subtype), MvPolynomial.map_map, eq_of_ring_hom_lem_52]; rfl
  have aux_sym_6595 : ∀ {y : a.A} {y' : T.F}, aux_sym_3623 b (ringHomAlgHomDef_25 T) υ 30 y' → y' = y → aux_sym_10005 (aux_sym_8270 F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans aux_sym_2187, fun e => (v.1.2 e).trans (Nat.cast_le.2 aux_sym_2187)⟩, v.2⟩
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := up
  exact ⟨c, 𝓔, aux_lem_18508 el aux_sym_4826 fs va pt fr hk aux_sym_3262 sh.toAuxStruct242 aux_sym_3597 dt aux_sym_8983 aux_sym_8594 (fun a P => T.ev x a.u ≠ 0 ∧ aux_sym_5458 m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, mvpolyFinsetCoeffDef_7 (aux_sym_8270 F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap aux_sym_4014 T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨aux_sym_8594, aux_sym_6786, cs, ρ, ⟨⟨aux_sym_874.1.trans aux_sym_2187, aux_sym_874.2.1, fun w y w' y' t =>
      aux_sym_874.2.2 w y w' y' fun P Q p r => t P Q (aux_sym_2248 p aux_sym_2187) (aux_sym_2248 r aux_sym_2187)⟩, fun i => ⟨aux_sym_6595 (st i) (congrArg Subtype.val (aux_sym_7726 i).1),
      fun t => aux_sym_6595 (S.le ((e2 i).2.1 t)) ((dt.aux_sym_10975 i).2 _).symm, fun j => ⟨aux_sym_6595 (S.le (h_step_29777 [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => aux_sym_6595 (S.le (h_step_45140 i j k)) (congrArg (fun M => (M j k).1) (aux_sym_7726 i).2.1)⟩⟩, fun i => ⟨aux_sym_6595 (h_step_1658 i) (congrArg (fun M => (M i).1) p1),
      fun j k => aux_sym_6595 (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (aux_sym_838 i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (aux_sym_2364 Q p).symm))).trans (sτ Q p).1).trans ((AuxNs4961.aux_sym_151 (by omega)).trans aux_sym_2187),
      fun e => aux_sym_6595 (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (aux_sym_2364 Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end aux_sym_4729.C.AuxNs5729
