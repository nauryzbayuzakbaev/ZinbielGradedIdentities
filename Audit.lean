import ZinbielGradedIdentities

/-!
# Axioms used by the formalized statements

Run `lake env lean Audit.lean`; the expected output is `axioms_audit.txt`.
-/

/-! ## Sections 1.1 and 1.2 -/

#print axioms ZinbielGradedIdentities.koszulSign_eq_pow
#print axioms ZinbielGradedIdentities.isZinbielSuperalgebra_iff_star
#print axioms ZinbielGradedIdentities.isZinbiel_iff_superalgebra_odd_eq_bot
#print axioms ZinbielGradedIdentities.product_mem_span_rnorm
#print axioms ZinbielGradedIdentities.leftPow_eq_span_rnorm
#print axioms ZinbielGradedIdentities.leftPow_eq_span_rnorm_homogeneous
#print axioms ZinbielGradedIdentities.leftPow_mul_leftPow_le
#print axioms ZinbielGradedIdentities.leftPow_finrank_succ_eq_bot
#print axioms ZinbielGradedIdentities.isNullFiliform_iff_nilpotencyIndex
#print axioms ZinbielGradedIdentities.c_odd_even
#print axioms ZinbielGradedIdentities.c_even_even
#print axioms ZinbielGradedIdentities.c_odd_odd
#print axioms ZinbielGradedIdentities.c_even_odd
#print axioms ZinbielGradedIdentities.c_pos_iff
#print axioms ZinbielGradedIdentities.Chain.e_eq_basis
#print axioms ZinbielGradedIdentities.Chain.e_eq_zero
#print axioms ZinbielGradedIdentities.Chain.e_ne_zero
#print axioms ZinbielGradedIdentities.Chain.leftPow_ne_bot
#print axioms ZinbielGradedIdentities.Chain.not_finite_chain_top
#print axioms ZinbielGradedIdentities.Chain.isIdeal_tail
#print axioms ZinbielGradedIdentities.Chain.idealSpan_eq_tail
#print axioms ZinbielGradedIdentities.NF.e_mul_e
#print axioms ZinbielGradedIdentities.NF.isZinbiel
#print axioms ZinbielGradedIdentities.NF.isNullFiliform
#print axioms ZinbielGradedIdentities.NF.unique
#print axioms ZinbielGradedIdentities.NF.exists_quotient_iso
#print axioms ZinbielGradedIdentities.NF.leftPow_succ_eq_bot
#print axioms ZinbielGradedIdentities.NFs.e_mul_e
#print axioms ZinbielGradedIdentities.NFs.isZinbielSuperalgebra
#print axioms ZinbielGradedIdentities.NFs.parity_one_ne_bot
#print axioms ZinbielGradedIdentities.NFs.isNullFiliform
#print axioms ZinbielGradedIdentities.NFs.unique
#print axioms ZinbielGradedIdentities.NFs.exists_quotient_iso
#print axioms ZinbielGradedIdentities.NFs.leftPow_succ_eq_bot
#print axioms ZinbielGradedIdentities.comp_ne_bot_iff
#print axioms ZinbielGradedIdentities.mem_Supp_trivialParity
#print axioms ZinbielGradedIdentities.equivalent_iff_maps_components
#print axioms ZinbielGradedIdentities.NF.Gam
#print axioms ZinbielGradedIdentities.NFs.Gam
#print axioms ZinbielGradedIdentities.NF.e_mem_Gam
#print axioms ZinbielGradedIdentities.NFs.e_mem_Gam
#print axioms ZinbielGradedIdentities.NF.Gam_one
#print axioms ZinbielGradedIdentities.NFs.Gam_one
#print axioms ZinbielGradedIdentities.NF.gradings_classification
#print axioms ZinbielGradedIdentities.NFs.gradings_classification
#print axioms ZinbielGradedIdentities.NF.gradings_classification_complex
#print axioms ZinbielGradedIdentities.NFs.gradings_classification_complex
#print axioms ZinbielGradedIdentities.NF.Gam_equivalent_iff
#print axioms ZinbielGradedIdentities.NFs.Gam_equivalent_iff
#print axioms ZinbielGradedIdentities.NFs.Gam_one_not_equivalent_Gam_two
#print axioms ZinbielGradedIdentities.NF.Gam_one_equivalent_Gam_zero

/-! ## Section 1.2, `n = ∞` -/

#print axioms ZinbielGradedIdentities.groupAlgebra_isReduced
#print axioms ZinbielGradedIdentities.NF.gradings_classification_top
#print axioms ZinbielGradedIdentities.NFs.gradings_classification_top
#print axioms ZinbielGradedIdentities.NF.gradings_classification_all
#print axioms ZinbielGradedIdentities.NFs.gradings_classification_all

/-! ## Section 1.3: the free Zinbiel superalgebra -/

#print axioms ZinbielGradedIdentities.shuffle_assoc
#print axioms ZinbielGradedIdentities.shuffle_comm
#print axioms ZinbielGradedIdentities.shuffle_zero_eq_sum
#print axioms ZinbielGradedIdentities.shuffle_koszul_sign
#print axioms ZinbielGradedIdentities.FreeZ.isZinbielSuperalgebra
#print axioms ZinbielGradedIdentities.FreeZ.isZinbiel
#print axioms ZinbielGradedIdentities.FreeZ.var_mem_parity
#print axioms ZinbielGradedIdentities.FreeZ.basis_eq_rnorm
#print axioms ZinbielGradedIdentities.FreeZ.exists_unique_hom
#print axioms ZinbielGradedIdentities.FreeZ.exists_unique_hom_algebra
#print axioms ZinbielGradedIdentities.FreeZ.multi_eq_span_products
#print axioms ZinbielGradedIdentities.FreeZ.exists_multilin_basis
#print axioms ZinbielGradedIdentities.FreeZ.finrank_multilin
#print axioms ZinbielGradedIdentities.FreeZ.multilin_zero
#print axioms ZinbielGradedIdentities.FreeZ.exists_reducedTensor_equiv
#print axioms ZinbielGradedIdentities.FreeZ.degGrading
#print axioms ZinbielGradedIdentities.FreeZ.var_mem_degGrading
#print axioms ZinbielGradedIdentities.FreeZ.degGrading_unique
#print axioms ZinbielGradedIdentities.Labels.grading
#print axioms ZinbielGradedIdentities.Labels.var_mem
#print axioms ZinbielGradedIdentities.Labels.exists_unique_graded_hom

/-! ## Section 1.3: graded identities and `T_G`-ideals -/

#print axioms ZinbielGradedIdentities.Labels.TG
#print axioms ZinbielGradedIdentities.Labels.mem_TG_iff_hom
#print axioms ZinbielGradedIdentities.Labels.isTIdeal_TG
#print axioms ZinbielGradedIdentities.Labels.tIdeal
#print axioms ZinbielGradedIdentities.Labels.isTIdeal_tIdeal
#print axioms ZinbielGradedIdentities.Labels.subset_tIdeal
#print axioms ZinbielGradedIdentities.Labels.tIdeal_le
#print axioms ZinbielGradedIdentities.Labels.var_mem_TG
#print axioms ZinbielGradedIdentities.Labels.trivialIds_subset_TG
#print axioms ZinbielGradedIdentities.Labels.IsTIdeal.multiProj_mem
#print axioms ZinbielGradedIdentities.Labels.IsTIdeal.eq_span_multihomogeneous
#print axioms ZinbielGradedIdentities.Labels.IsTIdeal.mem_tIdeal_of_multi_of_ne_zero
#print axioms ZinbielGradedIdentities.Labels.IsTIdeal.eq_tIdeal_multilinear

/-! ## Section 1.3: nilpotent algebras, equivalence, the Specht property -/

#print axioms ZinbielGradedIdentities.Labels.rnorm_mem_TG
#print axioms ZinbielGradedIdentities.Labels.TG_eq_tIdeal_nilp
#print axioms ZinbielGradedIdentities.Labels.exists_supp_equiv
#print axioms ZinbielGradedIdentities.Labels.mem_TG_iff_rename
#print axioms ZinbielGradedIdentities.Labels.TG_eq_tIdeal_supp
#print axioms ZinbielGradedIdentities.Labels.HasSpechtProperty
#print axioms ZinbielGradedIdentities.Labels.trivialIds_independent
#print axioms ZinbielGradedIdentities.trivialIds_independent_superLabels
#print axioms ZinbielGradedIdentities.Labels.eq_tIdeal_multilinIn
#print axioms ZinbielGradedIdentities.Labels.finite_canon
#print axioms ZinbielGradedIdentities.Labels.multilin_eq_map_canon
#print axioms ZinbielGradedIdentities.Labels.finiteDimensional_multilin
#print axioms ZinbielGradedIdentities.Labels.eq_tIdeal_canon
#print axioms ZinbielGradedIdentities.Labels.spechtMod_TG
#print axioms ZinbielGradedIdentities.Labels.specht_TG
#print axioms ZinbielGradedIdentities.hasSpechtProperty_of_nilpotent
#print axioms ZinbielGradedIdentities.hasSpechtProperty_of_nilpotent_even
#print axioms ZinbielGradedIdentities.Supp_finite
#print axioms ZinbielGradedIdentities.hasSpechtProperty_of_isNullFiliform
#print axioms ZinbielGradedIdentities.NF.hasSpechtProperty
#print axioms ZinbielGradedIdentities.NFs.hasSpechtProperty

/-! ## Section 1.4: the integral model (formal part) -/

#print axioms ZinbielGradedIdentities.IntegralModel.formalInt_X_pow
#print axioms ZinbielGradedIdentities.IntegralModel.PModel.isZinbiel
#print axioms ZinbielGradedIdentities.IntegralModel.exists_iso_NF
#print axioms ZinbielGradedIdentities.IntegralModel.exists_quotient_iso_NF
#print axioms ZinbielGradedIdentities.IntegralModel.prop_model_complex
#print axioms ZinbielGradedIdentities.IntegralModel.derivative_intMul
#print axioms ZinbielGradedIdentities.IntegralModel.intMul_add_intMul
#print axioms ZinbielGradedIdentities.IntegralModel.intMul_intMul
#print axioms ZinbielGradedIdentities.IntegralModel.intMul_monomials
#print axioms ZinbielGradedIdentities.IntegralModel.degree_intMul
#print axioms ZinbielGradedIdentities.IntegralModel.intMul_X_pow
#print axioms ZinbielGradedIdentities.IntegralModel.PModel.isIdeal_tail
#print axioms ZinbielGradedIdentities.IntegralModel.rnorm_e_eq
#print axioms ZinbielGradedIdentities.IntegralModel.cExplicit_pos
#print axioms ZinbielGradedIdentities.IntegralModel.rnorm_e_eq_complex
#print axioms ZinbielGradedIdentities.IntegralModel.evalWord_e_pos
#print axioms ZinbielGradedIdentities.IntegralModel.cExplicit_two
#print axioms ZinbielGradedIdentities.IntegralModel.e_mul_e_two
#print axioms ZinbielGradedIdentities.IntegralModel.eq_ratio

/-! ## Section 1.4: integrals over simplices (Proposition 7) -/

#print axioms ZinbielGradedIdentities.IntegralModel.mem_simplex_iff_chain
#print axioms ZinbielGradedIdentities.IntegralModel.integral_simplex_eq
#print axioms ZinbielGradedIdentities.IntegralModel.prop_coef_a
#print axioms ZinbielGradedIdentities.IntegralModel.prop_coef_a_neg
#print axioms ZinbielGradedIdentities.IntegralModel.prop_coef_b
#print axioms ZinbielGradedIdentities.IntegralModel.cw_eq_cExplicit
#print axioms ZinbielGradedIdentities.IntegralModel.prop_coef_p1
#print axioms ZinbielGradedIdentities.IntegralModel.prop_coef_p1_scale
#print axioms ZinbielGradedIdentities.IntegralModel.integral_simplex_one
#print axioms ZinbielGradedIdentities.IntegralModel.integral_deltaW

/-! ## Section 2.1: the ℤ-grading of NF_n (Lemma 8, Theorem 9, Corollary 10, Example 11) -/

#print axioms ZinbielGradedIdentities.NFZ.Gam_comp
#print axioms ZinbielGradedIdentities.NFZ.Gam_supp
#print axioms ZinbielGradedIdentities.NFZ.Gam_comp_ne_bot_iff
#print axioms ZinbielGradedIdentities.NFZ.finrank_Gam_comp
#print axioms ZinbielGradedIdentities.NFZ.R_mem_TG
#print axioms ZinbielGradedIdentities.NFZ.mul_mem_TG_of_lt
#print axioms ZinbielGradedIdentities.NFZ.I_le_T
#print axioms ZinbielGradedIdentities.NFZ.C1
#print axioms ZinbielGradedIdentities.NFZ.C2_vanish
#print axioms ZinbielGradedIdentities.NFZ.C2
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_step_Wx
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_step_ratio
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_step
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_list
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_of
#print axioms ZinbielGradedIdentities.NFZ.lem_prop
#print axioms ZinbielGradedIdentities.NFZ.lem_prop_of_not
#print axioms ZinbielGradedIdentities.NFZ.charOK_of_charZero
#print axioms ZinbielGradedIdentities.NFZ.charOK_of_charP
#print axioms ZinbielGradedIdentities.NFZ.eval_rn
#print axioms ZinbielGradedIdentities.NFZ.cNat_eq_cExplicit
#print axioms ZinbielGradedIdentities.NFZ.cNat_ne_zero
#print axioms ZinbielGradedIdentities.NFZ.thmA_multi
#print axioms ZinbielGradedIdentities.NFZ.thmA_of
#print axioms ZinbielGradedIdentities.NFZ.thmA_charP
#print axioms ZinbielGradedIdentities.NFZ.thmA
#print axioms ZinbielGradedIdentities.NFZ.zTab_isZinbiel
#print axioms ZinbielGradedIdentities.NFZ.bTab_mul_mul
#print axioms ZinbielGradedIdentities.NFZ.bTab_isZinbiel
#print axioms ZinbielGradedIdentities.NFZ.zGam_gens
#print axioms ZinbielGradedIdentities.NFZ.bGam_supp
#print axioms ZinbielGradedIdentities.NFZ.bGam_mul_ne_zero
#print axioms ZinbielGradedIdentities.NFZ.bGam_gens
#print axioms ZinbielGradedIdentities.NFZ.thmB_of
#print axioms ZinbielGradedIdentities.NFZ.thmB_charP
#print axioms ZinbielGradedIdentities.NFZ.thmB
#print axioms ZinbielGradedIdentities.NFZ.rn_mem_multi
#print axioms ZinbielGradedIdentities.NFZ.rn_not_mem_T
#print axioms ZinbielGradedIdentities.NFZ.rn_proportional
#print axioms ZinbielGradedIdentities.NFZ.thmC_any_of
#print axioms ZinbielGradedIdentities.NFZ.thmC_of
#print axioms ZinbielGradedIdentities.NFZ.thmC_charP
#print axioms ZinbielGradedIdentities.NFZ.thmC
#print axioms ZinbielGradedIdentities.NFZ.thmC_any
#print axioms ZinbielGradedIdentities.NFZ.cor_dim_of
#print axioms ZinbielGradedIdentities.NFZ.cor_dim
#print axioms ZinbielGradedIdentities.NFZ.cor_ratio_of
#print axioms ZinbielGradedIdentities.NFZ.cor_ratio
#print axioms ZinbielGradedIdentities.NFZ.example_n3
#print axioms ZinbielGradedIdentities.NFZ.example_n3_zinbiel
#print axioms ZinbielGradedIdentities.NFZ.two_mul_assoc
#print axioms ZinbielGradedIdentities.NFZ.example_n3_two
#print axioms ZinbielGradedIdentities.NFZ.example_n3_id

/-! ## Section 2.2: cyclic gradings (Propositions 12, 14, 15, Corollary 13) -/

#print axioms ZinbielGradedIdentities.Cyc.mem_T_one_iff
#print axioms ZinbielGradedIdentities.Cyc.Gam_comp_eq_span
#print axioms ZinbielGradedIdentities.Cyc.Gam_supp
#print axioms ZinbielGradedIdentities.Cyc.Gam_comp_eq_bot
#print axioms ZinbielGradedIdentities.Cyc.exists_unique_rep
#print axioms ZinbielGradedIdentities.Cyc.rep_le
#print axioms ZinbielGradedIdentities.Cyc.mem_P_iff
#print axioms ZinbielGradedIdentities.Cyc.mem_T_iff_basis
#print axioms ZinbielGradedIdentities.Cyc.poly_e
#print axioms ZinbielGradedIdentities.Cyc.e_ne_zero_iff
#print axioms ZinbielGradedIdentities.Cyc.moment
#print axioms ZinbielGradedIdentities.Cyc.moment_orthogonal
#print axioms ZinbielGradedIdentities.Cyc.codim_eq_rank
#print axioms ZinbielGradedIdentities.Cyc.word_e_pos
#print axioms ZinbielGradedIdentities.Cyc.word_mem_span
#print axioms ZinbielGradedIdentities.Cyc.mono_mem_T_iff
#print axioms ZinbielGradedIdentities.Cyc.exists_add_le
#print axioms ZinbielGradedIdentities.Cyc.Kn_eq_singleton
#print axioms ZinbielGradedIdentities.Cyc.cw_one
#print axioms ZinbielGradedIdentities.Cyc.top_codim
#print axioms ZinbielGradedIdentities.Cyc.top_mem_iff
#print axioms ZinbielGradedIdentities.Cyc.top_congr
#print axioms ZinbielGradedIdentities.Cyc.top_equiv
#print axioms ZinbielGradedIdentities.Cyc.top_trivial
#print axioms ZinbielGradedIdentities.Cyc.P2_eq
#print axioms ZinbielGradedIdentities.Cyc.choose_ratio
#print axioms ZinbielGradedIdentities.Cyc.deg2_iff
#print axioms ZinbielGradedIdentities.Cyc.deg2_A
#print axioms ZinbielGradedIdentities.Cyc.deg2_B
#print axioms ZinbielGradedIdentities.Cyc.deg2_C
#print axioms ZinbielGradedIdentities.Cyc.no_identities_deg2
#print axioms ZinbielGradedIdentities.Cyc.NF2_comm
#print axioms ZinbielGradedIdentities.Cyc.NF2_deg3

/-! ## Section 2.2: standard polynomials (Lemma 16, Theorem 17) -/

#print axioms ZinbielGradedIdentities.Std.vdm_zeros
#print axioms ZinbielGradedIdentities.Std.vdm_ne_zero
#print axioms ZinbielGradedIdentities.Std.region_connected
#print axioms ZinbielGradedIdentities.Std.vdm_sign
#print axioms ZinbielGradedIdentities.Std.vdm_pos
#print axioms ZinbielGradedIdentities.Std.integral_change
#print axioms ZinbielGradedIdentities.Std.sum_sign_integral
#print axioms ZinbielGradedIdentities.Std.det_eq_zero
#print axioms ZinbielGradedIdentities.Std.det_sign
#print axioms ZinbielGradedIdentities.Std.integral_det_ne_zero_iff
#print axioms ZinbielGradedIdentities.Std.St_mem_iff_Kn
#print axioms ZinbielGradedIdentities.Std.isLeast_sum
#print axioms ZinbielGradedIdentities.Std.thm_St
#print axioms ZinbielGradedIdentities.Std.thm_St_trivial
#print axioms ZinbielGradedIdentities.Std.thm_St_range
#print axioms ZinbielGradedIdentities.Std.St_e_ne_zero_iff
#print axioms ZinbielGradedIdentities.Std.act_mono
#print axioms ZinbielGradedIdentities.Std.Alt_eq_span
#print axioms ZinbielGradedIdentities.Std.Alt_inf_T

/-! ## Section 2.2: codimensions (statement and special cases of Conjecture 18) -/

#print axioms ZinbielGradedIdentities.Codim.codim_eq_c
#print axioms ZinbielGradedIdentities.Codim.T_eq_tIdeal
#print axioms ZinbielGradedIdentities.Codim.T_one_ne_tIdeal
#print axioms ZinbielGradedIdentities.Codim.c_eq_zero
#print axioms ZinbielGradedIdentities.Codim.c_self
#print axioms ZinbielGradedIdentities.Codim.c_eq_finrank_functionals
#print axioms ZinbielGradedIdentities.Codim.numInv_zero
#print axioms ZinbielGradedIdentities.Codim.conjecture_self
#print axioms ZinbielGradedIdentities.Codim.choose_le_iff
#print axioms ZinbielGradedIdentities.Codim.numInv_eq_factorial
#print axioms ZinbielGradedIdentities.Codim.conjecture_predicts
#print axioms ZinbielGradedIdentities.Codim.St_not_mem
#print axioms ZinbielGradedIdentities.Codim.conjecture_le_three
#print axioms ZinbielGradedIdentities.Codim.conjecture_four_five
#print axioms ZinbielGradedIdentities.Codim.conjecture_four_six
#print axioms ZinbielGradedIdentities.Codim.module_self

/-! ## Section 2.3: the algebra `NF_∞` (Theorem 19) -/

#print axioms ZinbielGradedIdentities.NFInf.gradings
#print axioms ZinbielGradedIdentities.NFInf.supp_Z
#print axioms ZinbielGradedIdentities.NFInf.supp_cyclic
#print axioms ZinbielGradedIdentities.NFInf.moment_top
#print axioms ZinbielGradedIdentities.NFInf.moment_poly
#print axioms ZinbielGradedIdentities.NFInf.separates
#print axioms ZinbielGradedIdentities.NFInf.dense_pow
#print axioms ZinbielGradedIdentities.NFInf.Phi_mul_ae_zero
#print axioms ZinbielGradedIdentities.NFInf.Phi_ae_zero
#print axioms ZinbielGradedIdentities.NFInf.deltaW_disjoint
#print axioms ZinbielGradedIdentities.NFInf.volume_deltaW_pos
#print axioms ZinbielGradedIdentities.NFInf.eq_zero_of_Phi_ae
#print axioms ZinbielGradedIdentities.NFInf.multilinear_eq_zero
#print axioms ZinbielGradedIdentities.NFInf.thmA
#print axioms ZinbielGradedIdentities.NFInf.thmA_ordinary
#print axioms ZinbielGradedIdentities.NFInf.generates_variety
#print axioms ZinbielGradedIdentities.NFInf.lem_prop_inf
#print axioms ZinbielGradedIdentities.NFInf.thmB_gen
#print axioms ZinbielGradedIdentities.NFInf.thmB_minimal
#print axioms ZinbielGradedIdentities.NFInf.thmB_basis
#print axioms ZinbielGradedIdentities.NFInf.thmB_basis_any
#print axioms ZinbielGradedIdentities.NFInf.not_spechtMod
#print axioms ZinbielGradedIdentities.NFInf.not_hasSpechtProperty

/-! ## Section 3.1: admissible monomials (Lemma 20) and the identities (S1)–(S5) (Lemma 21) -/

#print axioms ZinbielGradedIdentities.Sup.e_mul_e_eq_zero
#print axioms ZinbielGradedIdentities.Sup.even_mul_odd
#print axioms ZinbielGradedIdentities.Sup.mul_mem_evenOdd
#print axioms ZinbielGradedIdentities.Sup.lem_adm_A_eval
#print axioms ZinbielGradedIdentities.Sup.lem_adm_A_mem_TG
#print axioms ZinbielGradedIdentities.Sup.lem_adm_A_mem
#print axioms ZinbielGradedIdentities.Sup.rnorm_e
#print axioms ZinbielGradedIdentities.Sup.sum_parity
#print axioms ZinbielGradedIdentities.Sup.coefS_pos
#print axioms ZinbielGradedIdentities.Sup.lem_adm_B
#print axioms ZinbielGradedIdentities.Sup.lem_adm_B_eval
#print axioms ZinbielGradedIdentities.Sup.adm_odd_even
#print axioms ZinbielGradedIdentities.Sup.supp_GamZ
#print axioms ZinbielGradedIdentities.Sup.even_part
#print axioms ZinbielGradedIdentities.Sup.even_ratio
#print axioms ZinbielGradedIdentities.Sup.odd_symm
#print axioms ZinbielGradedIdentities.Sup.odd_triple
#print axioms ZinbielGradedIdentities.Sup.odd_triple_ratio
#print axioms ZinbielGradedIdentities.Sup.S1_mem
#print axioms ZinbielGradedIdentities.Sup.S2_mem
#print axioms ZinbielGradedIdentities.Sup.S3_mem
#print axioms ZinbielGradedIdentities.Sup.S4_mem
#print axioms ZinbielGradedIdentities.Sup.S5_mem
#print axioms ZinbielGradedIdentities.Sup.lem_S
#print axioms ZinbielGradedIdentities.Sup.I_le_TG
#print axioms ZinbielGradedIdentities.Sup.lem_S_complex

/-! ## Section 3.1: the `ℤ`-grading of `NF^s_n` (Lemma 22, Theorem 23, the example `n = 3`) -/

#print axioms ZinbielGradedIdentities.Sup.ok_iff
#print axioms ZinbielGradedIdentities.Sup.cList_coe
#print axioms ZinbielGradedIdentities.Sup.cList_OE
#print axioms ZinbielGradedIdentities.Sup.cM_admissible
#print axioms ZinbielGradedIdentities.Sup.cList_erase
#print axioms ZinbielGradedIdentities.Sup.cList_erase_head
#print axioms ZinbielGradedIdentities.Sup.parity_det
#print axioms ZinbielGradedIdentities.Sup.C1
#print axioms ZinbielGradedIdentities.Sup.C2
#print axioms ZinbielGradedIdentities.Sup.C3
#print axioms ZinbielGradedIdentities.Sup.C4
#print axioms ZinbielGradedIdentities.Sup.C5
#print axioms ZinbielGradedIdentities.Sup.Wx_mem
#print axioms ZinbielGradedIdentities.Sup.case1
#print axioms ZinbielGradedIdentities.Sup.case2
#print axioms ZinbielGradedIdentities.Sup.case3
#print axioms ZinbielGradedIdentities.Sup.lem_propS_list
#print axioms ZinbielGradedIdentities.Sup.lem_propS_of
#print axioms ZinbielGradedIdentities.Sup.lem_propS
#print axioms ZinbielGradedIdentities.Sup.cNFs_ne_zero
#print axioms ZinbielGradedIdentities.Sup.coefS_ne_zero
#print axioms ZinbielGradedIdentities.Sup.eval_rn
#print axioms ZinbielGradedIdentities.Sup.rn_not_mem_T
#print axioms ZinbielGradedIdentities.Sup.thmA_of
#print axioms ZinbielGradedIdentities.Sup.thmA_charP
#print axioms ZinbielGradedIdentities.Sup.thmA
#print axioms ZinbielGradedIdentities.Sup.thmB_basis_of
#print axioms ZinbielGradedIdentities.Sup.thmB_basis_charP
#print axioms ZinbielGradedIdentities.Sup.thmB_basis
#print axioms ZinbielGradedIdentities.Sup.thmB_adm
#print axioms ZinbielGradedIdentities.Sup.thmB_nonadm
#print axioms ZinbielGradedIdentities.Sup.Q_mul
#print axioms ZinbielGradedIdentities.Sup.Q_mul_mul
#print axioms ZinbielGradedIdentities.Sup.Q_mul_star
#print axioms ZinbielGradedIdentities.Sup.Q_isZinbiel
#print axioms ZinbielGradedIdentities.Sup.Q_even_mul
#print axioms ZinbielGradedIdentities.Sup.Q_odd_comm
#print axioms ZinbielGradedIdentities.Sup.Q_supp
#print axioms ZinbielGradedIdentities.Sup.Q_gens
#print axioms ZinbielGradedIdentities.Sup.Q_values
#print axioms ZinbielGradedIdentities.Sup.mon_symm
#print axioms ZinbielGradedIdentities.Sup.thmC_three_of
#print axioms ZinbielGradedIdentities.Sup.thmC_one_of
#print axioms ZinbielGradedIdentities.Sup.thmC_not_mem_of
#print axioms ZinbielGradedIdentities.Sup.thmC
#print axioms ZinbielGradedIdentities.Sup.thmC_not_mem
#print axioms ZinbielGradedIdentities.Sup.two_needed
#print axioms ZinbielGradedIdentities.Sup.two_suffice
#print axioms ZinbielGradedIdentities.Sup.one_generates
#print axioms ZinbielGradedIdentities.Sup.gens_not_minimal
#print axioms ZinbielGradedIdentities.Sup.not_finitely_generated
#print axioms ZinbielGradedIdentities.Sup.finite_mod_trivial
#print axioms ZinbielGradedIdentities.Sup.trivial_not_from_binomial
#print axioms ZinbielGradedIdentities.Sup.example_supp
#print axioms ZinbielGradedIdentities.Sup.example_T3
#print axioms ZinbielGradedIdentities.Sup.example_even
#print axioms ZinbielGradedIdentities.Sup.example_products

/-! ## Section 3.2: cyclic gradings of `NF^s_n` (Proposition 25) -/

#print axioms ZinbielGradedIdentities.SCyc.comp_inf_parity
#print axioms ZinbielGradedIdentities.SCyc.mem_supp_iff
#print axioms ZinbielGradedIdentities.SCyc.kap_isLeast
#print axioms ZinbielGradedIdentities.SCyc.parity_of_even
#print axioms ZinbielGradedIdentities.SCyc.index_progression
#print axioms ZinbielGradedIdentities.SCyc.supercyc_A
#print axioms ZinbielGradedIdentities.SCyc.supercyc_B
#print axioms ZinbielGradedIdentities.SCyc.cwk_eval
#print axioms ZinbielGradedIdentities.SCyc.supercyc_B_nonadm
#print axioms ZinbielGradedIdentities.SCyc.mono_basis
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_one
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_two
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_subspaces
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_supp
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_identities
#print axioms ZinbielGradedIdentities.SCyc.supercyc_C_generated
#print axioms ZinbielGradedIdentities.SCyc.evenOdd_mem
#print axioms ZinbielGradedIdentities.SCyc.oddComm_mem
#print axioms ZinbielGradedIdentities.SCyc.trivial_not_from_U
#print axioms ZinbielGradedIdentities.SCyc.further_identities

/-! ## Section 3.3: the model of `NF^s_∞`, blocks (Propositions 26, 28, Lemma 27) -/

#print axioms ZinbielGradedIdentities.SMod.products
#print axioms ZinbielGradedIdentities.SMod.product_types
#print axioms ZinbielGradedIdentities.SMod.prop_supermodel
#print axioms ZinbielGradedIdentities.SMod.isZinbielSuperalgebra
#print axioms ZinbielGradedIdentities.SMod.NFs_top_isZinbielSuperalgebra
#print axioms ZinbielGradedIdentities.SMod.prop_supermodel_complex
#print axioms ZinbielGradedIdentities.SMod.pair_adjacent
#print axioms ZinbielGradedIdentities.SMod.lem_blocks
#print axioms ZinbielGradedIdentities.SMod.lem_blocks_lead
#print axioms ZinbielGradedIdentities.SMod.blocks_unique
#print axioms ZinbielGradedIdentities.SMod.beta_word
#print axioms ZinbielGradedIdentities.SMod.beta_eq_iff
#print axioms ZinbielGradedIdentities.SMod.suffix_value
#print axioms ZinbielGradedIdentities.SMod.blockvalue_lead
#print axioms ZinbielGradedIdentities.SMod.Ib_eq_integral
#print axioms ZinbielGradedIdentities.SMod.prop_blockvalue
#print axioms ZinbielGradedIdentities.SMod.eq_of_eval_pos

/-! ## Section 3.3: the identities of `NF^s_∞` (Theorem 29 and the remark after it) -/

#print axioms ZinbielGradedIdentities.SInf.zmap_block
#print axioms ZinbielGradedIdentities.SInf.zmap_lead
#print axioms ZinbielGradedIdentities.SInf.value_one
#print axioms ZinbielGradedIdentities.SInf.fm_spec
#print axioms ZinbielGradedIdentities.SInf.value_monomial
#print axioms ZinbielGradedIdentities.SInf.mu_support
#print axioms ZinbielGradedIdentities.SInf.nu_zero
#print axioms ZinbielGradedIdentities.SInf.U_disjoint
#print axioms ZinbielGradedIdentities.SInf.mu_U
#print axioms ZinbielGradedIdentities.SInf.alpha_zero
#print axioms ZinbielGradedIdentities.SInf.U_subset
#print axioms ZinbielGradedIdentities.SInf.step1_swap
#print axioms ZinbielGradedIdentities.SInf.step1_nonadm
#print axioms ZinbielGradedIdentities.SInf.step1_eq
#print axioms ZinbielGradedIdentities.SInf.lcm_eq
#print axioms ZinbielGradedIdentities.SInf.psi_span
#print axioms ZinbielGradedIdentities.SInf.thmB_iff
#print axioms ZinbielGradedIdentities.SInf.thmB_outside
#print axioms ZinbielGradedIdentities.SInf.thmB_basis
#print axioms ZinbielGradedIdentities.SInf.thmA
#print axioms ZinbielGradedIdentities.SInf.thmC
#print axioms ZinbielGradedIdentities.SInf.remark_one
#print axioms ZinbielGradedIdentities.SInf.remark_degree_two
#print axioms ZinbielGradedIdentities.SInf.remark_contrast

/-! ## Section 4.1: a derivation of `NF_∞` and the identities of `NF_n` (Lemma 31, Theorem 32 (A), (B)) -/

#print axioms ZinbielGradedIdentities.Der.leftPow_eq_span
#print axioms ZinbielGradedIdentities.Der.O_eq
#print axioms ZinbielGradedIdentities.Der.monomial_eval
#print axioms ZinbielGradedIdentities.Der.eval_eq_cf
#print axioms ZinbielGradedIdentities.Der.multilinear_mdeg
#print axioms ZinbielGradedIdentities.Der.cl_poly
#print axioms ZinbielGradedIdentities.Der.mem_T_iff_levels
#print axioms ZinbielGradedIdentities.Der.D_e
#print axioms ZinbielGradedIdentities.Der.D_mul
#print axioms ZinbielGradedIdentities.Der.model_mon
#print axioms ZinbielGradedIdentities.Der.D_model
#print axioms ZinbielGradedIdentities.Der.model_leibniz
#print axioms ZinbielGradedIdentities.Der.derivation_multilinear
#print axioms ZinbielGradedIdentities.Der.level_eq
#print axioms ZinbielGradedIdentities.Der.vanish_pred
#print axioms ZinbielGradedIdentities.Der.vanish_le
#print axioms ZinbielGradedIdentities.Der.thmA_iff
#print axioms ZinbielGradedIdentities.Der.thmA_rank
#print axioms ZinbielGradedIdentities.Der.levelMatrix_row
#print axioms ZinbielGradedIdentities.Der.T_generated
#print axioms ZinbielGradedIdentities.Der.monomial_mem_T
#print axioms ZinbielGradedIdentities.Der.L_apply
#print axioms ZinbielGradedIdentities.Der.level_succ_iff
#print axioms ZinbielGradedIdentities.Der.integral_coord
#print axioms ZinbielGradedIdentities.Der.cl_eq_L
#print axioms ZinbielGradedIdentities.Der.mem_T_iff_L
#print axioms ZinbielGradedIdentities.Der.sum_L
#print axioms ZinbielGradedIdentities.Der.thmB_iff
#print axioms ZinbielGradedIdentities.Der.independent_iff_span
#print axioms ZinbielGradedIdentities.Der.v_swap
#print axioms ZinbielGradedIdentities.Der.span_differences
#print axioms ZinbielGradedIdentities.Der.sum_v
#print axioms ZinbielGradedIdentities.Der.span_v
#print axioms ZinbielGradedIdentities.Der.numInv_one
#print axioms ZinbielGradedIdentities.Der.thmB_codim
#print axioms ZinbielGradedIdentities.Der.thmB_conjecture
#print axioms ZinbielGradedIdentities.LNF.leibniz
#print axioms ZinbielGradedIdentities.LNF.mul_mul_eq_zero
#print axioms ZinbielGradedIdentities.LNF.eval_eq_zero
#print axioms ZinbielGradedIdentities.LNF.codim_eq_zero
#print axioms ZinbielGradedIdentities.LNF.codim_top

/-! ## Section 4.1: the identities of `NF_n`, `n ≤ 3`, and the nilpotency (Theorem 32 (C), Theorem 33 (A), (B)) -/

#print axioms ZinbielGradedIdentities.Small.comm_steps
#print axioms ZinbielGradedIdentities.Small.comm_nilp
#print axioms ZinbielGradedIdentities.Small.assoc_steps
#print axioms ZinbielGradedIdentities.Small.assoc_nilp
#print axioms ZinbielGradedIdentities.Small.length_suffices
#print axioms ZinbielGradedIdentities.Small.subgroups_generate
#print axioms ZinbielGradedIdentities.Small.W_symm
#print axioms ZinbielGradedIdentities.Small.V_mul
#print axioms ZinbielGradedIdentities.Small.W_steps
#print axioms ZinbielGradedIdentities.Small.thmA
#print axioms ZinbielGradedIdentities.Small.thmA_one
#print axioms ZinbielGradedIdentities.Small.adjId_mem_T
#print axioms ZinbielGradedIdentities.Small.J_adjacent
#print axioms ZinbielGradedIdentities.Small.J_differences
#print axioms ZinbielGradedIdentities.Small.J_symm
#print axioms ZinbielGradedIdentities.Small.J_pow
#print axioms ZinbielGradedIdentities.Small.J_monomials
#print axioms ZinbielGradedIdentities.Small.thmB_nilp
#print axioms ZinbielGradedIdentities.Small.thmB_gen
#print axioms ZinbielGradedIdentities.Small.thmB_multilinear
#print axioms ZinbielGradedIdentities.Small.T_eq_tIdeal_le
#print axioms ZinbielGradedIdentities.Small.nilp_of_lower
#print axioms ZinbielGradedIdentities.Small.nilp_one
#print axioms ZinbielGradedIdentities.Small.deg_three
#print axioms ZinbielGradedIdentities.Small.deg_two_NF_two
#print axioms ZinbielGradedIdentities.Small.monomials_three
#print axioms ZinbielGradedIdentities.Small.deg_two_NF_three
#print axioms ZinbielGradedIdentities.Small.top_iff
#print axioms ZinbielGradedIdentities.Small.top_span
#print axioms ZinbielGradedIdentities.Small.rename_gens
#print axioms ZinbielGradedIdentities.Small.span_renamings
#print axioms ZinbielGradedIdentities.Small.component_g₁
#print axioms ZinbielGradedIdentities.Small.component_g₂
#print axioms ZinbielGradedIdentities.Small.functional_g₁
#print axioms ZinbielGradedIdentities.Small.functional_g₂
#print axioms ZinbielGradedIdentities.Small.T_one
#print axioms ZinbielGradedIdentities.Small.T_two
#print axioms ZinbielGradedIdentities.Small.T_three
#print axioms ZinbielGradedIdentities.Small.minimal_one
#print axioms ZinbielGradedIdentities.Small.minimal_two
#print axioms ZinbielGradedIdentities.Small.minimal_three

/-! ## Section 4.1: the identities of `NF_4` (Theorem 33 (C)) -/

#print axioms ZinbielGradedIdentities.NF4.P3_T_iff
#print axioms ZinbielGradedIdentities.NF4.sum_of_pos
#print axioms ZinbielGradedIdentities.NF4.P3_T_finrank
#print axioms ZinbielGradedIdentities.NF4.g_mem
#print axioms ZinbielGradedIdentities.NF4.St_mem
#print axioms ZinbielGradedIdentities.NF4.P3_regular
#print axioms ZinbielGradedIdentities.NF4.pos_equivariant
#print axioms ZinbielGradedIdentities.NF4.pos_surjective
#print axioms ZinbielGradedIdentities.NF4.St_sign
#print axioms ZinbielGradedIdentities.NF4.g_ne_zero
#print axioms ZinbielGradedIdentities.NF4.g_sign
#print axioms ZinbielGradedIdentities.NF4.Vg_finrank
#print axioms ZinbielGradedIdentities.NF4.Vg_irreducible
#print axioms ZinbielGradedIdentities.NF4.P3_T_decomposition
#print axioms ZinbielGradedIdentities.NF4.deg_two
#print axioms ZinbielGradedIdentities.NF4.conseq_g
#print axioms ZinbielGradedIdentities.NF4.conseq_St
#print axioms ZinbielGradedIdentities.NF4.thmC_minimal
#print axioms ZinbielGradedIdentities.NF4.top_iff_four
#print axioms ZinbielGradedIdentities.NF4.step1_map
#print axioms ZinbielGradedIdentities.NF4.step1_factor
#print axioms ZinbielGradedIdentities.NF4.step2_products
#print axioms ZinbielGradedIdentities.NF4.step2_mem
#print axioms ZinbielGradedIdentities.NF4.step2_rel
#print axioms ZinbielGradedIdentities.NF4.step3_b
#print axioms ZinbielGradedIdentities.NF4.step3_sum
#print axioms ZinbielGradedIdentities.NF4.step3_diff
#print axioms ZinbielGradedIdentities.NF4.step3_six
#print axioms ZinbielGradedIdentities.NF4.step3_quarter
#print axioms ZinbielGradedIdentities.NF4.step3_symm
#print axioms ZinbielGradedIdentities.NF4.step3_opposite
#print axioms ZinbielGradedIdentities.NF4.step3_three
#print axioms ZinbielGradedIdentities.NF4.step3_all
#print axioms ZinbielGradedIdentities.NF4.W_eq
#print axioms ZinbielGradedIdentities.NF4.P4_T_le
#print axioms ZinbielGradedIdentities.NF4.thmC_gen
#print axioms ZinbielGradedIdentities.LNF.leib_two
#print axioms ZinbielGradedIdentities.LNF.leib_indep_left
#print axioms ZinbielGradedIdentities.LNF.leib_indep_right

/-! ### Corollaries 34 (`cor:relfree`) and 35 (`cor:NFinfcod`) -/
#print axioms ZinbielGradedIdentities.RF.exists_mul
#print axioms ZinbielGradedIdentities.RF.T_spanned
#print axioms ZinbielGradedIdentities.RF.Rd_direct
#print axioms ZinbielGradedIdentities.RF.Rd_mul
#print axioms ZinbielGradedIdentities.RF.Rs_eq
#print axioms ZinbielGradedIdentities.RF.corA_zero
#print axioms ZinbielGradedIdentities.RF.no_ident_one
#print axioms ZinbielGradedIdentities.RF.no_ident_square
#print axioms ZinbielGradedIdentities.RF.no_ident_two
#print axioms ZinbielGradedIdentities.RF.corA_one
#print axioms ZinbielGradedIdentities.RF.corA_two
#print axioms ZinbielGradedIdentities.RF.eq_sum_co
#print axioms ZinbielGradedIdentities.RF.B_value
#print axioms ZinbielGradedIdentities.RF.B_iff
#print axioms ZinbielGradedIdentities.RF.word_ones
#print axioms ZinbielGradedIdentities.RF.corB_span
#print axioms ZinbielGradedIdentities.RF.card_multidegrees
#print axioms ZinbielGradedIdentities.RF.corB_dim
#print axioms ZinbielGradedIdentities.RF.CL_eq
#print axioms ZinbielGradedIdentities.RF.C_position
#print axioms ZinbielGradedIdentities.RF.C_occurrences
#print axioms ZinbielGradedIdentities.RF.C_formula
#print axioms ZinbielGradedIdentities.RF.C_derivation
#print axioms ZinbielGradedIdentities.RF.C_iff
#print axioms ZinbielGradedIdentities.RF.C_exchange
#print axioms ZinbielGradedIdentities.RF.C_neighbours
#print axioms ZinbielGradedIdentities.RF.C_sum
#print axioms ZinbielGradedIdentities.RF.C_surjective
#print axioms ZinbielGradedIdentities.RF.C_independent
#print axioms ZinbielGradedIdentities.RF.corC_component
#print axioms ZinbielGradedIdentities.RF.card_support
#print axioms ZinbielGradedIdentities.RF.corC_dim
#print axioms ZinbielGradedIdentities.RF.D_word
#print axioms ZinbielGradedIdentities.RF.D_component
#print axioms ZinbielGradedIdentities.RF.corD
#print axioms ZinbielGradedIdentities.RF.LR_dim
#print axioms ZinbielGradedIdentities.RF.LR_dim_top
#print axioms ZinbielGradedIdentities.RF.formula_small
#print axioms ZinbielGradedIdentities.RF.corE
#print axioms ZinbielGradedIdentities.RF.inf_no_identities
#print axioms ZinbielGradedIdentities.RF.inf_free
#print axioms ZinbielGradedIdentities.RF.Fm_free
#print axioms ZinbielGradedIdentities.RF.inf_codim

/-! ## Section 4.2: the orbits and the images of polynomials (Lemma 36, Theorem 37, Example 38) -/

#print axioms ZinbielGradedIdentities.Im.model
#print axioms ZinbielGradedIdentities.Im.psi_mul
#print axioms ZinbielGradedIdentities.Im.exists_compInv
#print axioms ZinbielGradedIdentities.Im.psi_aut
#print axioms ZinbielGradedIdentities.Im.aut_leftPow
#print axioms ZinbielGradedIdentities.Im.mem_O_iff
#print axioms ZinbielGradedIdentities.Im.exists_root
#print axioms ZinbielGradedIdentities.Im.psi_e
#print axioms ZinbielGradedIdentities.Im.orbits
#print axioms ZinbielGradedIdentities.Im.orbits_partition
#print axioms ZinbielGradedIdentities.Im.eval_congr
#print axioms ZinbielGradedIdentities.Im.img_stable
#print axioms ZinbielGradedIdentities.Im.thmA
#print axioms ZinbielGradedIdentities.Im.union_not_space
#print axioms ZinbielGradedIdentities.Im.union_space
#print axioms ZinbielGradedIdentities.Im.thmA_space
#print axioms ZinbielGradedIdentities.Im.thmA_ideal
#print axioms ZinbielGradedIdentities.Im.B_value
#print axioms ZinbielGradedIdentities.Im.thmB
#print axioms ZinbielGradedIdentities.Im.B_level
#print axioms ZinbielGradedIdentities.Im.thmB_image
#print axioms ZinbielGradedIdentities.Im.thmB_space
#print axioms ZinbielGradedIdentities.Im.circ_assoc_comm
#print axioms ZinbielGradedIdentities.Im.C_component
#print axioms ZinbielGradedIdentities.Im.C_model_power
#print axioms ZinbielGradedIdentities.Im.C_model_circ
#print axioms ZinbielGradedIdentities.Im.C_power
#print axioms ZinbielGradedIdentities.Im.C_poly
#print axioms ZinbielGradedIdentities.Im.C_ord
#print axioms ZinbielGradedIdentities.Im.thmC
#print axioms ZinbielGradedIdentities.Im.thmC_space
#print axioms ZinbielGradedIdentities.Im.ex_word
#print axioms ZinbielGradedIdentities.Im.ex_comm
#print axioms ZinbielGradedIdentities.Im.ex_St
#print axioms ZinbielGradedIdentities.Im.ex_square

/-! ### Multihomogeneous polynomials (Theorem 39, Example 40) -/

#print axioms ZinbielGradedIdentities.Im.lin_mem
#print axioms ZinbielGradedIdentities.Im.lin_diag
#print axioms ZinbielGradedIdentities.Im.lin_polar
#print axioms ZinbielGradedIdentities.Im.lin_notMem
#print axioms ZinbielGradedIdentities.Im.mhA
#print axioms ZinbielGradedIdentities.Im.mhB
#print axioms ZinbielGradedIdentities.Im.psiR_model
#print axioms ZinbielGradedIdentities.Im.psiR
#print axioms ZinbielGradedIdentities.Im.mhC
#print axioms ZinbielGradedIdentities.Im.mhD
#print axioms ZinbielGradedIdentities.Im.mhD_suff
#print axioms ZinbielGradedIdentities.Im.ex1_multi
#print axioms ZinbielGradedIdentities.Im.ex1_formula
#print axioms ZinbielGradedIdentities.Im.ex1_coef
#print axioms ZinbielGradedIdentities.Im.ex1_levels
#print axioms ZinbielGradedIdentities.Im.ex1_S
#print axioms ZinbielGradedIdentities.Im.ex1_img
#print axioms ZinbielGradedIdentities.Im.ex2_multi
#print axioms ZinbielGradedIdentities.Im.ex2_value
#print axioms ZinbielGradedIdentities.Im.ex2_N
#print axioms ZinbielGradedIdentities.Im.linear_not_space
#print axioms ZinbielGradedIdentities.Im.mhB_strict

/-! ### The infinite-dimensional case (Proposition 41) -/

#print axioms ZinbielGradedIdentities.Inf.hat_product
#print axioms ZinbielGradedIdentities.Inf.incl_hom
#print axioms ZinbielGradedIdentities.Inf.hat_zinbiel
#print axioms ZinbielGradedIdentities.Inf.hat_model
#print axioms ZinbielGradedIdentities.Inf.Fil_ideal
#print axioms ZinbielGradedIdentities.Inf.OH_eq
#print axioms ZinbielGradedIdentities.Inf.subst_aut
#print axioms ZinbielGradedIdentities.Inf.orbits
#print axioms ZinbielGradedIdentities.Inf.not_identity
#print axioms ZinbielGradedIdentities.Inf.thmA
#print axioms ZinbielGradedIdentities.Inf.thmA_space
#print axioms ZinbielGradedIdentities.Inf.thmA_ideal
#print axioms ZinbielGradedIdentities.Inf.levels
#print axioms ZinbielGradedIdentities.Inf.thmB
#print axioms ZinbielGradedIdentities.Inf.thmB_space
#print axioms ZinbielGradedIdentities.Inf.Fil_series
#print axioms ZinbielGradedIdentities.Inf.Fil_ne_span
#print axioms ZinbielGradedIdentities.Inf.thmC
#print axioms ZinbielGradedIdentities.Inf.thmC_space
#print axioms ZinbielGradedIdentities.Inf.mhA
#print axioms ZinbielGradedIdentities.Inf.mhB
#print axioms ZinbielGradedIdentities.Inf.mhC
#print axioms ZinbielGradedIdentities.Inf.mhD
#print axioms ZinbielGradedIdentities.Inf.B_span
#print axioms ZinbielGradedIdentities.Inf.trunc_close
#print axioms ZinbielGradedIdentities.Inf.B_dense
#print axioms ZinbielGradedIdentities.Inf.B_linear
#print axioms ZinbielGradedIdentities.Inf.B_equal
#print axioms ZinbielGradedIdentities.Inf.nonneg_image
#print axioms ZinbielGradedIdentities.Inf.comm_image
#print axioms ZinbielGradedIdentities.Inf.img_ne_span

/-! ## Section 5.1: the identities of `NF^s_n` (Lemma 42, Theorem 43) -/

#print axioms ZinbielGradedIdentities.SDer.mem_T
#print axioms ZinbielGradedIdentities.SDer.U_generate
#print axioms ZinbielGradedIdentities.SDer.U_mem
#print axioms ZinbielGradedIdentities.SDer.value_mem
#print axioms ZinbielGradedIdentities.SDer.xy_spec
#print axioms ZinbielGradedIdentities.SDer.omega_eq
#print axioms ZinbielGradedIdentities.SDer.cs_spec
#print axioms ZinbielGradedIdentities.SDer.level_parity
#print axioms ZinbielGradedIdentities.SDer.mem_T_iff_levels
#print axioms ZinbielGradedIdentities.SDer.Nq_spec
#print axioms ZinbielGradedIdentities.SDer.D_basis
#print axioms ZinbielGradedIdentities.SDer.D_even
#print axioms ZinbielGradedIdentities.SDer.model_basis
#print axioms ZinbielGradedIdentities.SDer.D_model
#print axioms ZinbielGradedIdentities.SDer.model_leibniz
#print axioms ZinbielGradedIdentities.SDer.even_odd_leibniz
#print axioms ZinbielGradedIdentities.SDer.D_mul
#print axioms ZinbielGradedIdentities.SDer.D_multilinear
#print axioms ZinbielGradedIdentities.SDer.mu_spec
#print axioms ZinbielGradedIdentities.SDer.level_eq
#print axioms ZinbielGradedIdentities.SDer.van_pred
#print axioms ZinbielGradedIdentities.SDer.mu_const
#print axioms ZinbielGradedIdentities.SDer.thmA_monomial
#print axioms ZinbielGradedIdentities.SDer.thmA_big
#print axioms ZinbielGradedIdentities.SDer.thmA_levels
#print axioms ZinbielGradedIdentities.SDer.thmA
#print axioms ZinbielGradedIdentities.SDer.cs_mono
#print axioms ZinbielGradedIdentities.SDer.thmA_rank
#print axioms ZinbielGradedIdentities.SDer.kappa_unique
#print axioms ZinbielGradedIdentities.SDer.kappa_coef
#print axioms ZinbielGradedIdentities.SDer.thmB
#print axioms ZinbielGradedIdentities.SDer.thmB_empty
#print axioms ZinbielGradedIdentities.SDer.right_factor
#print axioms ZinbielGradedIdentities.SDer.thmC
#print axioms ZinbielGradedIdentities.SDer.thmC_finite
#print axioms ZinbielGradedIdentities.SDer.thmC_U
#print axioms ZinbielGradedIdentities.SDer.thmC_U_one
#print axioms ZinbielGradedIdentities.SDer.thmD_const
#print axioms ZinbielGradedIdentities.SDer.thmD
#print axioms ZinbielGradedIdentities.SDer.thmD_poly

/-! ## Section 5.1: minimal bases for `n ≤ 3` (Theorem 44) -/

#print axioms ZinbielGradedIdentities.SSm.mem_Ids
#print axioms ZinbielGradedIdentities.SSm.nf1
#print axioms ZinbielGradedIdentities.SSm.words_X1
#print axioms ZinbielGradedIdentities.SSm.thmA_gen
#print axioms ZinbielGradedIdentities.SSm.thmA_min
#print axioms ZinbielGradedIdentities.SSm.B_products
#print axioms ZinbielGradedIdentities.SSm.B_triple
#print axioms ZinbielGradedIdentities.SSm.B2_zinbiel
#print axioms ZinbielGradedIdentities.SSm.B3_zinbiel
#print axioms ZinbielGradedIdentities.SSm.B4_zinbiel
#print axioms ZinbielGradedIdentities.SSm.B1_ids
#print axioms ZinbielGradedIdentities.SSm.B2_ids
#print axioms ZinbielGradedIdentities.SSm.B3_ids
#print axioms ZinbielGradedIdentities.SSm.B4_ids
#print axioms ZinbielGradedIdentities.SSm.nf2
#print axioms ZinbielGradedIdentities.SSm.gen2_sub
#print axioms ZinbielGradedIdentities.SSm.weight_two
#print axioms ZinbielGradedIdentities.SSm.monomials_two
#print axioms ZinbielGradedIdentities.SSm.words_two
#print axioms ZinbielGradedIdentities.SSm.thmB_gen
#print axioms ZinbielGradedIdentities.SSm.thmB_min
#print axioms ZinbielGradedIdentities.SSm.nf3
#print axioms ZinbielGradedIdentities.SSm.gen3_sub
#print axioms ZinbielGradedIdentities.SSm.P11_three
#print axioms ZinbielGradedIdentities.SSm.P03_three
#print axioms ZinbielGradedIdentities.SSm.P03_span
#print axioms ZinbielGradedIdentities.SSm.even_left
#print axioms ZinbielGradedIdentities.SSm.odd_odd_even
#print axioms ZinbielGradedIdentities.SSm.shape_four
#print axioms ZinbielGradedIdentities.SSm.words_three
#print axioms ZinbielGradedIdentities.SSm.thmC_gen
#print axioms ZinbielGradedIdentities.SSm.B_ids
#print axioms ZinbielGradedIdentities.SSm.thmC_min

/-! ## Section 5.2: images on `NF^s_n` (Lemma 45, Theorem 46, Example 47) -/

#print axioms ZinbielGradedIdentities.SIm.ord_spec
#print axioms ZinbielGradedIdentities.SIm.parity_count
#print axioms ZinbielGradedIdentities.SIm.img_parity
#print axioms ZinbielGradedIdentities.SIm.V_eq
#print axioms ZinbielGradedIdentities.SIm.aut_invariant
#print axioms ZinbielGradedIdentities.SIm.model
#print axioms ZinbielGradedIdentities.SIm.psi_series
#print axioms ZinbielGradedIdentities.SIm.psi_lead
#print axioms ZinbielGradedIdentities.SIm.psi_aut
#print axioms ZinbielGradedIdentities.SIm.OS_form
#print axioms ZinbielGradedIdentities.SIm.trans_even
#print axioms ZinbielGradedIdentities.SIm.trans_odd
#print axioms ZinbielGradedIdentities.SIm.exists_aut
#print axioms ZinbielGradedIdentities.SIm.orbits
#print axioms ZinbielGradedIdentities.SIm.orbits_partition
#print axioms ZinbielGradedIdentities.SIm.img_stable
#print axioms ZinbielGradedIdentities.SIm.thmA
#print axioms ZinbielGradedIdentities.SIm.union_not_space
#print axioms ZinbielGradedIdentities.SIm.union_space
#print axioms ZinbielGradedIdentities.SIm.thmA_space
#print axioms ZinbielGradedIdentities.SIm.thmA_V
#print axioms ZinbielGradedIdentities.SIm.thmB
#print axioms ZinbielGradedIdentities.SIm.B_value
#print axioms ZinbielGradedIdentities.SIm.B_level
#print axioms ZinbielGradedIdentities.SIm.thmB_image
#print axioms ZinbielGradedIdentities.SIm.thmB_space
#print axioms ZinbielGradedIdentities.SIm.one_poly
#print axioms ZinbielGradedIdentities.SIm.C_even
#print axioms ZinbielGradedIdentities.SIm.thmC
#print axioms ZinbielGradedIdentities.SIm.thmC_space
#print axioms ZinbielGradedIdentities.SIm.C_arith
#print axioms ZinbielGradedIdentities.SIm.D_model
#print axioms ZinbielGradedIdentities.SIm.pw_ord
#print axioms ZinbielGradedIdentities.SIm.thmD
#print axioms ZinbielGradedIdentities.SIm.thmD_space
#print axioms ZinbielGradedIdentities.SIm.D_value
#print axioms ZinbielGradedIdentities.SIm.ex_mult
#print axioms ZinbielGradedIdentities.SIm.ex_odd
#print axioms ZinbielGradedIdentities.SIm.ex_even

/-! ## Section 5.3: the infinite-dimensional superalgebra (Proposition 48) -/

#print axioms ZinbielGradedIdentities.SHat.ids_U
#print axioms ZinbielGradedIdentities.SHat.ids_basis
#print axioms ZinbielGradedIdentities.SHat.relfree_not_free
#print axioms ZinbielGradedIdentities.SHat.free_one
#print axioms ZinbielGradedIdentities.SHat.hat_product
#print axioms ZinbielGradedIdentities.SHat.OS_iff
#print axioms ZinbielGradedIdentities.SHat.hat_model
#print axioms ZinbielGradedIdentities.SHat.psi_aut
#print axioms ZinbielGradedIdentities.SHat.exists_aut
#print axioms ZinbielGradedIdentities.SHat.orbits
#print axioms ZinbielGradedIdentities.SHat.thmA
#print axioms ZinbielGradedIdentities.SHat.thmA_space
#print axioms ZinbielGradedIdentities.SHat.thmA_V
#print axioms ZinbielGradedIdentities.SHat.VH_ne_span
#print axioms ZinbielGradedIdentities.SHat.levels
#print axioms ZinbielGradedIdentities.SHat.thmB_image
#print axioms ZinbielGradedIdentities.SHat.thmB_space
#print axioms ZinbielGradedIdentities.SHat.thmC
#print axioms ZinbielGradedIdentities.SHat.thmC_space
#print axioms ZinbielGradedIdentities.SHat.thmD
#print axioms ZinbielGradedIdentities.SHat.thmD_space
#print axioms ZinbielGradedIdentities.SHat.B_span
#print axioms ZinbielGradedIdentities.SHat.trunc_close
#print axioms ZinbielGradedIdentities.SHat.B_dense

/-! ## Introduction: the reduction to the gradings of the list, Main results (E), (F) -/

#print axioms ZinbielGradedIdentities.Labels.exists_renaming
#print axioms ZinbielGradedIdentities.Labels.exists_renaming_even
#print axioms ZinbielGradedIdentities.NF.reduction
#print axioms ZinbielGradedIdentities.NFs.reduction
#print axioms ZinbielGradedIdentities.Im.multilinear_ideal
#print axioms ZinbielGradedIdentities.SIm.multilinear_space
