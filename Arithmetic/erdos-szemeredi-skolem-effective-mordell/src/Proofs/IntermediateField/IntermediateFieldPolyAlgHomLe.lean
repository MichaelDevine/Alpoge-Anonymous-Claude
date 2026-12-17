module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceLe
public import Proofs.WittVector.WittIntermediateFieldPolyMem
import all Proofs.WittVector.WittIntermediateFieldPolyMem

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295 aux_sym_5167.V.aux_sym_7037
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {ψ φ A : Type} [CommRing A] {t : AuxNs4206 s ψ φ A} {c : AuxNs4972 s ψ φ}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem AuxNs4206.AuxNs5487.prime_le_lem_10 (h : t.AuxNs5487 c) (hT : AuxStruct81) (hs : s.AuxNs5898 (G^[i] b))
    (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 15] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j j' : auxDef_13761 s.σ.g) (m : ℕ),
      j.1.1 * m + j'.1.1 = p + 1 → ∀ C : ∀ x : AuxNs2342 p A, AuxNs4184 t.base x,
        aux_decl_236 p (t.small c f) ^ p *
          aux_decl_236 p (t.classes.scale f (.inl j) ^ m * t.classes.scale f (.inl j')) *
          (fun x => (C x).auxDef_4657 j j' m) ∈ submoduleDef_114 p (t.aux_sym_69 c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, h_step_19628, hD⟩ := aux_sym_10522.AuxNs5487.trace_prime_le_lem hG h.base h.classes aux_sym_8921.classes
  have hr : Fintype.card (Fin s.β.r) ≤ G^[i] b := by rw [Fintype.card_fin]; exact hs.branch.values
  have hpd : s.σ.auxDef_1669 * s.β.d ≤ G^[i + 4] b :=
    hG.aux_sym_351 (hs.model.aux_le_lem_3215 hG) (hG.up hs.branch.degree (by omega))
  have hsq : 20 * Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 4] b := by
    have h2 : Fintype.card (Fin s.β.r) ^ 2 ≤ G^[i + 3] b := by rw [sq]; exact hG.up (hG.aux_sym_351 hr hr) (by omega)
    exact hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) h2
  have h_step_39258 : 4 * D ≤ G^[i + 6] b := hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 3) (by norm_num)) h_step_19628
  have hk : s.σ.auxDef_1669 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1 ≤ G^[i + 15] b := by
    have e1 := hG.aux_sym_266 hpd hsq
    have e2 := hG.aux_sym_266 e1 (hG.aux_le_lem_107 (i := i + 3) (by norm_num : 3 ≤ 1000))
    have aux_sym_7858 := hG.aux_sym_266 e2 (hG.up h_step_39258 (by omega))
    exact hG.up (hG.aux_le_lem_105 aux_sym_7858) (by omega)
  refine ⟨s.σ.auxDef_1669 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1, hk,
    fun p _ hkp f j₁ j₂ m hm C => ?_⟩
  have hp : s.σ.auxDef_1669 * s.β.d < p := by omega
  have h_step_28542 : 4 ≤ j₁.1.1 := (Finset.mem_Icc.1 j₁.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have aux_sym_4595 : t.small c f ∈ t.aux_sym_69 c (.inr f) := Set.mem_insert _ _
  have aux_sym_446 : t.classes.aux_sym_69 c.toAuxStruct161 t.base f ⊆ t.aux_sym_69 c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres h_step_23817 using fun x => trace_linear_map_eq_lem_2 (k := aux_sym_1256.aux_sym_7932 p)
    (AuxNs4184.aux_lem_6576 (C x) h.base)
  set sc : AuxNs2342 p A → auxDef_12251 s.σ.g → aux_sym_1256.aux_sym_7932 p := fun x => (t.classes.ringHomDef_94 x.aux_sym_269).scale f
  have hinj : ∀ x : AuxNs2342 p A, Function.Injective fun l => (x (t.base.aux_sym_42 l)).coeff 0 := fun x =>
    ((h.base.map x.aux_sym_269).aux_lem_14109 (C x).aux_sym_5632).injective
  have h_step_28292 : ∀ q ∈ c.fld_391 f,
      (fun x : AuxNs2342 p A => AuxNs150.auxDef_3910 (fun l => (x (t.base.aux_sym_42 l)).coeff 0) q) ∈
        (auxDef_1566 p (t.aux_sym_69 c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : AuxNs2342 p A => AuxNs150.auxDef_3910 (fun l => (x (t.base.aux_sym_42 l)).coeff 0) q) =
        aux_decl_236 p (t.base.aux_sym_177 q) := by
      funext x
      have e := AuxNs1848.aux_lem_14704 (h.base.map x.aux_sym_269).branch (c.ne_of_mem f q hq)
      rw [AuxNs1848.aux_eq_lem_9404] at e
      exact e.symm
    rw [he]
    exact aux_mem_lem_2674 (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have aux_sym_1520 : aux_decl_236 p (t.small c f) ^ p ∈ (auxDef_1566 p (t.aux_sym_69 c (.inr f))).level p := by
    have aux_sym_5406 := aux_lem_4412 (aux_mem_lem_2674 (p := p) aux_sym_4595) p
    rw [mul_one] at aux_sym_5406
    exact aux_sym_5406
  have h_step_206 : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), AuxNs150.AuxStruct121 (c.fld_391 f) T i' j' →
      ∃ G ∈ AuxNs150.polySubmoduleCoeffDef (auxDef_1566 p (t.aux_sym_69 c (.inr f))) (D * (m + 2)), ∀ x : AuxNs2342 p A,
        (C x).traceDef_8 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
            algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯
              ((x (t.base.aux_sym_42 j')).coeff 0 - (x (t.base.aux_sym_42 i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) (C x).auxDef_236 -
                algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯ ((x (t.base.aux_sym_42 i')).coeff 0)) /
                algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯
                  ((x (t.base.aux_sym_42 j')).coeff 0 - (x (t.base.aux_sym_42 i')).coeff 0))
              (AuxNs150.auxDef_8968 (AuxNs150.auxDef_3910 fun l => (x (t.base.aux_sym_42 l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) (C x).auxDef_236 -
                algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯ ((x (t.base.aux_sym_42 i')).coeff 0)) /
                algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯
                  ((x (t.base.aux_sym_42 j')).coeff 0 - (x (t.base.aux_sym_42 i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => aux_sym_1256.aux_sym_7932 p) x)) := by
    intro T i' j' hc
    let v : auxDef_58 (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, h_step_52439⟩ := hD p f (.inr v) (c.fld_2657 f v hc) (Pi.single (.inl j₁) m + Pi.single (.inl j₂) 1)
    rw [aux_eq_lem_200] at hQ
    refine ⟨Q, mem_of_prime_lem_22 aux_sym_446 hQ, fun x => ?_⟩
    have hQx := h_step_52439 x (C x).aux_sym_5632
    rw [prod_eq_lem_85] at hQx
    exact (C x).alg_hom_aeval_eq_of_trace_lem h.base (sc x) hm v hQx rfl rfl
  have key := hT.fld_1780 p (aux_sym_1256.aux_sym_7932 p) (Fin s.β.r) (AuxNs2342 p A) (auxDef_1566 p (t.aux_sym_69 c (.inr f)))
    (fun l x => x (t.base.aux_sym_42 l)) (fun x => (aux_sym_1256.aux_sym_7932 p)⟮(C x).auxDef_236⟯)
    (fun x => AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) (C x).auxDef_236)
    (fun x => (C x).traceDef_8 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m) res
    (aux_decl_236 p (t.small c f) ^ p) (c.fld_391 f) (D * (m + 2)) hinj hres h_step_28292 aux_sym_1520
    (fun i' j' hij => h.mem_of_prime_lem_65 hT p f hij) h_step_206 Finset.univ c.root (c.aux_sym_939 f)
  have heq : aux_decl_236 p (t.small c f) ^ p *
      aux_decl_236 p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) *
        (fun x => (C x).auxDef_4657 j₁ j₂ m) = fun x => (aux_decl_236 p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.aux_sym_42 l)).coeff 0)
            ((C x).traceDef_8 (sc x (.inl j₁) ^ m * sc x (.inl j₂)) j₁ j₂ m *
              aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) (C x).auxDef_236)
                (AuxNs150.wittPolyCoeffDef p (x (t.base.aux_sym_42 l)) - AuxNs150.wittPolyCoeffDef p (x (t.base.aux_sym_42 c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : aux_decl_236 p (t.classes.scale f (.inl j₁) ^ m * t.classes.scale f (.inl j₂)) x =
        sc x (.inl j₁) ^ m * sc x (.inl j₂) := by
      change x.aux_sym_269 _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).coeff_aeval_eq_of_trace_lem h.base hp (h_step_23817 x) _ hm c.root
  rw [heq]
  refine aux_lem_8859 subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have aux_sym_3668 : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D aux_sym_3668
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.auxDef_1669 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem AuxNs4206.AuxNs5487.prime_le_lem_11 (h : t.AuxNs5487 c) (hT : AuxStruct81) (hs : s.AuxNs5898 (G^[i] b))
    (hc : c.AuxNs5898 (G^[i] b)) (aux_sym_8921 : t.AuxNs5898 (auxDef_12916 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 20] b, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : auxDef_13761 s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : AuxNs2342 p A, AuxNs4184 t.base x, ∃ r ∈ submoduleDef_114 p (t.aux_sym_69 c (.inr f)) (k * p),
        (fun x => (C x).auxDef_4657 c.auxDef_4502 j m) = aux_decl_236 p (t.aux_sym_199 c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, h_step_25386, hk₀⟩ := h.prime_le_lem_10 hG hT hs aux_sym_8921
  have h_step_20240 : 16 * (8 * s.σ.g - 8) ≤ G^[i + 4] b :=
    hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (aux_le_lem_5056 hG hs.model.aux_sym_2928)
  have hk : k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3 ≤ G^[i + 20] b := by
    have e1 := hG.aux_sym_266 h_step_25386 (hG.up h_step_20240 (by omega))
    have e2 := hG.aux_sym_266 e1 (hG.up hc.aux_sym_930 (by omega))
    exact hG.up (hG.aux_sym_266 e2 (hG.aux_le_lem_107 (i := i + 15) (by norm_num : 3 ≤ 1000))) (by omega)
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, hk, fun p _ hkp f j m hj hm C => ?_⟩
  have h_step_3397 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.auxDef_4502 j m hm C
  rw [h.aux_sym_2450 f, h.fld_1550 f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have h_step_42409 : t.base.aux_sym_4614 ^ e ∈ t.aux_sym_69 c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨aux_decl_236 p (t.base.aux_sym_4614 ^ e) ^ r' * (aux_decl_236 p (t.small c f) ^ p *
    aux_decl_236 p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.aux_sym_4614 ^ (c.A * e)) *
      fun x => (C x).auxDef_4657 c.auxDef_4502 j m), ?_, ?_⟩
  · have h1 := aux_mem_lem_1003 (aux_lem_4412 (aux_mem_lem_2674 (p := p) h_step_42409) r') hS
    refine aux_lem_8859 subset_rfl ?_ h1
    have h_step_19514 : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : aux_decl_236 p (t.small c f) * aux_decl_236 p (t.auxDef_5467 c f) = 1 := by
      rw [← map_mul, h.aux_eq_lem_7034, map_one]
    have hq : aux_decl_236 p t.base.q * aux_decl_236 p t.base.aux_sym_4614 = 1 := by
      rw [← map_mul, h.base.fld_2027, map_one]
    have aux_sym_4200 : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [AuxNs4206.aux_sym_199, map_mul, map_pow, ← pow_mul, aux_sym_4200]
    calc (fun x => (C x).auxDef_4657 c.auxDef_4502 j m) =
        (aux_decl_236 p (t.small c f) * aux_decl_236 p (t.auxDef_5467 c f)) ^ p *
          (aux_decl_236 p t.base.q * aux_decl_236 p t.base.aux_sym_4614) ^ (e * (p + r' + c.A)) *
            fun x => (C x).auxDef_4657 c.auxDef_4502 j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end aux_sym_5167.aux_sym_3096
